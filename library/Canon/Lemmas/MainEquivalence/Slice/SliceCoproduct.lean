import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartCoverEdges
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject

/-!
# Base changes of slices are coproducts

Let `π : Q ⟶ P` be a left fibration with an initial vertex `z` over a quasicategory.  An initial
vertex of the base change of `π` to the vertices under `w` is a vertex under `w` and under the image
of `z`: it is their coproduct in the homotopy category.

## Main results

* `MainEquivalence.existsUnique_of_isStronglyInitial`
* `MainEquivalence.exists_edge_of_map`: maps of `Q` over `P` act on the coproduct.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open SSet.ArrowVertex (pullbackSimplex fst_pullbackSimplex snd_pullbackSimplex)

noncomputable section

namespace MainEquivalence

variable {P Q : SSet.{u + 1}} {π : Q ⟶ P} {w : P _⦋0⦌}

/-- The sides of a triangle whose second side is constant have one class. -/
theorem homotopyHom_eq_of_compStruct [Quasicategory P] {x y : P _⦋0⦌} {e e' : Edge x y}
    (t : Edge.CompStruct e (Edge.id y) e') : homotopyHom e = homotopyHom e' :=
  ((congrArg (homotopyHom e ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
    (Category.comp_id _)).symm.trans ((TwoCells.nonempty_compStruct_iff e (Edge.id y) e').1 ⟨t⟩)

/-- An edge of a pullback with given components. -/
theorem exists_edge_pullback_of_eq {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C}
    {x x' : (pullback f g) _⦋0⦌}
    (l : Edge ((pullback.fst f g).app _ x) ((pullback.fst f g).app _ x'))
    (m : Edge ((pullback.snd f g).app _ x) ((pullback.snd f g).app _ x'))
    (h : f.app _ l.edge = g.app _ m.edge) :
    ∃ e : Edge x x', (pullback.fst f g).app _ e.edge = l.edge ∧
      (pullback.snd f g).app _ e.edge = m.edge := by
  refine ⟨Edge.mk (pullbackSimplex l.edge m.edge h) (pullbackSimplex_ext ?_ ?_)
    (pullbackSimplex_ext ?_ ?_), fst_pullbackSimplex _ _ h, snd_pullbackSimplex _ _ h⟩
  · rw [δ_naturality_apply, fst_pullbackSimplex, l.src_eq]
  · rw [δ_naturality_apply, snd_pullbackSimplex, m.src_eq]
  · rw [δ_naturality_apply, fst_pullbackSimplex, l.tgt_eq]
  · rw [δ_naturality_apply, snd_pullbackSimplex, m.tgt_eq]

/-- The edge from `w` to the vertex under a vertex of the base change. -/
def underEdge (q : (pullback (altSlice.forget (SSet.const w : Δ[0] ⟶ P)) π) _⦋0⦌) :
    Edge w (π.app _ ((pullback.snd _ π).app _ q)) :=
  (slicePointEdge ((pullback.fst _ π).app _ q)).ofEq rfl
    (congrArg (fun h : _ ⟶ P => h.app _ q) pullback.condition)

section Initial

variable [Quasicategory P] (hπ : leftFibrations π) {z : Q _⦋0⦌} (hz : IsStronglyInitial z)

include hπ in
/-- Two vertices over `y` with edges from one vertex that have one class in `P` are joined by an
edge over the identity of `y`. -/
theorem exists_edge_over_id {x x' : Q _⦋0⦌} {y : P _⦋0⦌} (c : Edge z x) (c' : Edge z x')
    (hx : π.app _ x = y) (hx' : π.app _ x' = y)
    (h : homotopyHom ((c.map π).ofEq rfl hx) = homotopyHom ((c'.map π).ofEq rfl hx')) :
    ∃ m : Edge x x', π.app _ m.edge = (Edge.id y).edge := by
  obtain ⟨ω⟩ := (TwoCells.nonempty_compStruct_iff ((c.map π).ofEq rfl hx) (Edge.id y)
    ((c'.map π).ofEq rfl hx')).2 ((congrArg (_ ≫ ·)
      (Truncated.HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans h))
  obtain ⟨τ, h₂, h₁, hτ⟩ := hπ.exists_triangle c.edge c'.edge ω.simplex
    (c.src_eq.trans c'.src_eq.symm) ω.d₂ ω.d₁
  refine ⟨Edge.mk (Q.δ 0 τ) ?_ ?_, ?_⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (Q.δ 0) h₂).trans c.tgt_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (Q.δ 0) h₁).trans c'.tgt_eq)
  · change π.app _ (Q.δ 0 τ) = _
    rw [δ_naturality_apply, hτ, ω.d₀]

variable {q : (pullback (altSlice.forget (SSet.const w : Δ[0] ⟶ P)) π) _⦋0⦌}
  (hq : IsStronglyInitial q) (ε : Edge z ((pullback.snd _ π).app _ q))

include hπ hz hq in
/-- **The base change of a slice is a coproduct.** -/
theorem existsUnique_of_isStronglyInitial {y : P _⦋0⦌} (f : homotopyObj (π.app _ z) ⟶ homotopyObj y)
    (g : homotopyObj w ⟶ homotopyObj y) :
    ∃! t : homotopyObj (π.app _ ((pullback.snd _ π).app _ q)) ⟶ homotopyObj y,
      homotopyHom (ε.map π) ≫ t = f ∧ homotopyHom (underEdge q) ≫ t = g := by
  let σ := altSlice.forget (SSet.const w : Δ[0] ⟶ P)
  have : Quasicategory Q := quasicategory_of_leftFibrations hπ
  have hv : ∀ {n : ℕ} (x : (pullback σ π) _⦋n⦌), σ.app _ ((pullback.fst σ π).app _ x) =
      π.app _ ((pullback.snd σ π).app _ x) :=
    fun x => congrArg (fun h : _ ⟶ P => h.app _ x) pullback.condition
  refine existsUnique_of_exists_of_unique ?_ fun t t' ht ht' => ?_
  · obtain ⟨φ, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨γ, rfl⟩ := TwoCells.exists_homMk_eq g
    obtain ⟨y₂, φ₂, hy₂, hφ₂⟩ := hπ.exists_edge_lift z φ
    obtain ⟨l, hl, hlγ⟩ := exists_slicePointEdge_eq γ
    let x : (pullback σ π) _⦋0⦌ := pullbackSimplex l y₂ (hl.trans hy₂.symm)
    have hx₁ : (pullback.fst σ π).app _ x = l := fst_pullbackSimplex _ _ _
    have hx₂ : (pullback.snd σ π).app _ x = y₂ := snd_pullbackSimplex _ _ _
    obtain ⟨E⟩ := hq.nonempty_edge x
    let E₂ := (E.map (pullback.snd σ π)).ofEq rfl hx₂
    obtain ⟨t⟩ := hz.nonempty_compStruct ε E₂ φ₂
    obtain ⟨t'⟩ := nonempty_compStruct_slicePointEdge (E.map (pullback.fst σ π))
    refine ⟨homotopyHom ((E₂.map π).ofEq rfl hy₂), (TwoCells.nonempty_compStruct_iff _ _ _).1
      ⟨(t.map π).ofEq rfl rfl hφ₂⟩, (TwoCells.nonempty_compStruct_iff _ _ _).1
      ⟨t'.ofEq rfl (hv E.edge) ((congrArg (fun l => (slicePointEdge l).edge) hx₁).trans hlγ)⟩⟩
  · obtain ⟨τ, rfl⟩ := TwoCells.exists_homMk_eq t
    obtain ⟨τ', rfl⟩ := TwoCells.exists_homMk_eq t'
    obtain ⟨γ, rfl⟩ := TwoCells.exists_homMk_eq g
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (underEdge q) τ γ).2 ht.2
    obtain ⟨s'⟩ := (TwoCells.nonempty_compStruct_iff (underEdge q) τ' γ).2 ht'.2
    obtain ⟨y₂, E₂, hy₂, hE₂⟩ := hπ.exists_edge_lift _ τ
    obtain ⟨y₂', E₂', hy₂', hE₂'⟩ := hπ.exists_edge_lift _ τ'
    obtain ⟨l, hl, hlγ⟩ := exists_slicePointEdge_eq γ
    -- the ends over `Q` are joined over the identity of `y`
    have key {x : Q _⦋0⦌} (E : Edge ((pullback.snd σ π).app _ q) x) (hx : π.app _ x = y)
        {τ : Edge (π.app _ ((pullback.snd σ π).app _ q)) y} (hE : π.app _ E.edge = τ.edge)
        (hτ : homotopyHom (ε.map π) ≫ homotopyHom τ = f) :
        ∃ c : Edge z x, homotopyHom ((c.map π).ofEq rfl hx) = f := by
      obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (homotopyHom ε ≫ homotopyHom E)
      obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff ε E c).2 hc.symm
      exact ⟨c, ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨(t.map π).ofEq rfl hE rfl⟩).symm.trans
        hτ⟩
    obtain ⟨c, hc⟩ := key E₂ hy₂ hE₂ ht.1
    obtain ⟨c', hc'⟩ := key E₂' hy₂' hE₂' ht'.1
    obtain ⟨m, hm⟩ := exists_edge_over_id hπ c c' hy₂ hy₂' (hc.trans hc'.symm)
    -- the two edges of the base change
    obtain ⟨E₁, hE₁⟩ := exists_edge_of_compStruct_slicePointEdge
      (d := τ.ofEq (hv q).symm hl.symm) (s.ofEq rfl rfl hlγ.symm)
    obtain ⟨E₁', hE₁'⟩ := exists_edge_of_compStruct_slicePointEdge
      (d := τ'.ofEq (hv q).symm hl.symm) (s'.ofEq rfl rfl hlγ.symm)
    let x : (pullback σ π) _⦋0⦌ := pullbackSimplex l y₂ (hl.trans hy₂.symm)
    have hx₁ : (pullback.fst σ π).app _ x = l := fst_pullbackSimplex _ _ _
    have hx₂ : (pullback.snd σ π).app _ x = y₂ := snd_pullbackSimplex _ _ _
    let x' : (pullback σ π) _⦋0⦌ := pullbackSimplex l y₂' (hl.trans hy₂'.symm)
    have hx₁' : (pullback.fst σ π).app _ x' = l := fst_pullbackSimplex _ _ _
    have hx₂' : (pullback.snd σ π).app _ x' = y₂' := snd_pullbackSimplex _ _ _
    obtain ⟨E, -, hE⟩ := exists_edge_pullback_of_eq (x := q) (x' := x) (E₁.ofEq rfl hx₁.symm)
      (E₂.ofEq rfl hx₂.symm) (hE₁.trans hE₂.symm)
    obtain ⟨E', -, hE'⟩ := exists_edge_pullback_of_eq (x := q) (x' := x') (E₁'.ofEq rfl hx₁'.symm)
      (E₂'.ofEq rfl hx₂'.symm) (hE₁'.trans hE₂'.symm)
    obtain ⟨M, -, hM⟩ := exists_edge_pullback_of_eq (x := x) (x' := x')
      ((Edge.id l).ofEq hx₁.symm hx₁'.symm) (m.ofEq hx₂.symm hx₂'.symm)
      (((σ_naturality_apply σ 0 l).trans (congrArg (P.σ 0) hl)).trans hm.symm)
    obtain ⟨T⟩ := hq.nonempty_compStruct E M E'
    exact homotopyHom_eq_of_compStruct ((T.map (pullback.snd σ π ≫ π)).ofEq
      ((congrArg (π.app _) hE).trans hE₂) ((congrArg (π.app _) hM).trans hm)
      ((congrArg (π.app _) hE').trans hE₂'))

include hz in
/-- **A map of `Q` over `P` acts on the base change**, and so on the coproduct. -/
theorem exists_edge_of_map (H : Q ⟶ Q) (hH : H ≫ π = π) (κ : Edge z (H.app _ z))
    (a : Edge q ((pullback.map (altSlice.forget (SSet.const w : Δ[0] ⟶ P)) π
      (altSlice.forget (SSet.const w : Δ[0] ⟶ P)) π (𝟙 _) H (𝟙 _) (by simp)
        ((Category.comp_id π).trans hH.symm)).app _ q)) :
    ∃ ψ : Edge (π.app _ ((pullback.snd _ π).app _ q)) (π.app _ ((pullback.snd _ π).app _ q)),
      ψ.edge = π.app _ ((pullback.snd _ π).app _ a.edge) ∧
      (∃ c, Nonempty (Edge.CompStruct (ε.map π) ψ c) ∧ Nonempty (Edge.CompStruct
        ((κ.map π).ofEq rfl (congrArg (fun h : Q ⟶ P => h.app _ z) hH)) (ε.map π) c)) ∧
      Nonempty (Edge.CompStruct (underEdge q) ψ (underEdge q)) := by
  let σ := altSlice.forget (SSet.const w : Δ[0] ⟶ P)
  let H' : pullback σ π ⟶ pullback σ π := pullback.map σ π σ π (𝟙 _) H (𝟙 _) (by simp)
    ((Category.comp_id π).trans hH.symm)
  have h₁ : H' ≫ pullback.fst σ π = pullback.fst σ π :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have h₂ : H' ≫ pullback.snd σ π = pullback.snd σ π ≫ H := pullback.lift_snd _ _ _
  have hπ' : ∀ {n : ℕ} (x : Q _⦋n⦌), π.app _ (H.app _ x) = π.app _ x :=
    fun x => congrArg (fun h : Q ⟶ P => h.app _ x) hH
  have hq₂ : (pullback.snd σ π).app _ (H'.app _ q) = H.app _ ((pullback.snd σ π).app _ q) :=
    congrArg (fun h : pullback σ π ⟶ Q => h.app _ q) h₂
  let a₂ : Edge ((pullback.snd σ π).app _ q) (H.app _ ((pullback.snd σ π).app _ q)) :=
    (a.map (pullback.snd σ π)).ofEq rfl hq₂
  obtain ⟨c⟩ := hz.nonempty_edge (H.app _ ((pullback.snd σ π).app _ q))
  obtain ⟨t⟩ := hz.nonempty_compStruct ε a₂ c
  obtain ⟨t'⟩ := hz.nonempty_compStruct κ (ε.map H) c
  obtain ⟨s⟩ := nonempty_compStruct_slicePointEdge (a.map (pullback.fst σ π))
  refine ⟨(a₂.map π).ofEq rfl (hπ' _), rfl, ⟨(c.map π).ofEq rfl (hπ' _),
    ⟨(t.map π).ofEq rfl rfl rfl⟩, ⟨(t'.map π).ofEq rfl (hπ' _) rfl⟩⟩, ⟨s.ofEq rfl ?_ ?_⟩⟩
  · exact congrArg (fun h : pullback σ π ⟶ P => h.app _ a.edge) pullback.condition
  · exact congrArg (fun l => (slicePointEdge l).edge)
      (congrArg (fun h : pullback σ π ⟶ _ => h.app _ q) h₁)

end Initial

end MainEquivalence
