import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.NerveLift

/-!
# Extension of maps to a nerve by objects that are terminal over the base

Let `P : E ⥤ B` be a functor and let a map from a simplicial set to the nerve of `B` be lifted to
`E` on the simplices over a set of vertices to which only edges from the set go.  If the other
vertices have lifts to which maps are the same as below, the lift extends.

## Main results

* `SatakeTheory.exists_extension_of_terminal`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace SatakeTheory

variable {E B : Type (u + 1)} [Category.{u} E] [Category.{u} B]

/-- Equal chains of one arrow between the same objects have equal arrows. -/
theorem eq_of_mk₁_eq {a b : B} {f g : a ⟶ b} (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) :
    f = g := by
  have := (Arrow.mk_eq_mk_iff _ _).1 (congrArg (fun z : ComposableArrows B 1 => Arrow.mk z.hom) h)
  obtain ⟨_, _, e⟩ := this
  exact e.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The arrows of the faces of a triangle compose. -/
theorem mk₁_comp_eq {X : SSet.{u + 1}} (K : X ⟶ nerve B) (x : X _⦋2⦌) {a b c : B} {m : a ⟶ b}
    {n : b ⟶ c} (hm : ComposableArrows.mk₁ m = K.app _ (X.δ 2 x))
    (hn : ComposableArrows.mk₁ n = K.app _ (X.δ 0 x)) :
    ComposableArrows.mk₁ (m ≫ n) = K.app _ (X.δ 1 x) := by
  rw [δ_naturality_apply] at hm hn ⊢
  obtain ⟨F, hF⟩ : ∃ F : ComposableArrows B 2, F = K.app _ x := ⟨_, rfl⟩
  rw [← hF] at hm hn ⊢
  have h₁ : Arrow.mk m = Arrow.mk (ComposableArrows.map' F 0 1) :=
    congrArg (fun z : ComposableArrows B 1 => Arrow.mk z.hom) hm
  have h₂ : Arrow.mk n = Arrow.mk (ComposableArrows.map' F 1 2) :=
    congrArg (fun z : ComposableArrows B 1 => Arrow.mk z.hom) hn
  obtain ⟨rfl, rfl, e₁⟩ := (Arrow.mk_eq_mk_iff _ _).1 h₁
  obtain ⟨_, rfl, e₂⟩ := (Arrow.mk_eq_mk_iff _ _).1 h₂
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [e₁, e₂, eqToHom_refl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp,
    Category.comp_id, Category.comp_id]
  exact (ComposableArrows.map'_comp F 0 1 2).symm.trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A chain of one arrow is given by an arrow between any names of its objects. -/
theorem exists_mk₁_eq (h : ComposableArrows B 1) {a b : B} (ha : a = h.obj 0) (hb : b = h.obj 1) :
    ∃ f : a ⟶ b, ComposableArrows.mk₁ f = h := by
  subst ha hb
  exact ⟨h.hom, ComposableArrows.mk₁_hom h⟩

/-- The last vertex of an edge. -/
theorem vertexOf_edge_last {C : SSet.{u + 1}} {c c' : C _⦋0⦌} (e : SSet.Edge c c') :
    vertexOf e.edge (Fin.last _) = c' :=
  (congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => C.map f.op e.edge)
    (SimplexCategory.Hom.ext_zero_left _ _)).trans e.tgt_eq

/-- The value of a map on a face of a simplex. -/
theorem app_eq_of_δ_eq {X Y : SSet.{u + 1}} (K : X ⟶ Y) {n : ℕ} {i : Fin (n + 2)} {z : X _⦋n + 1⦌}
    {c : X _⦋n⦌} (h : X.δ i z = c) : K.app _ c = Y.δ i (K.app _ z) := by
  rw [← h, δ_naturality_apply]

/-- The value of a map to a nerve on the degenerate edge of a vertex. -/
theorem mk₁_id_eq {X : SSet.{u + 1}} (K : X ⟶ nerve B) (c : X _⦋0⦌) {b : B}
    (h : b = nerveEquiv (K.app _ c)) : ComposableArrows.mk₁ (𝟙 b) = K.app _ (X.σ 0 c) := by
  rw [h, σ_naturality_apply]
  exact (nerve.σ_zero_nerveEquiv_symm (nerveEquiv (K.app _ c))).symm.trans
    (congrArg _ (nerveEquiv.symm_apply_apply _))

variable (P : E ⥤ B) {C : SSet.{u + 1}} (H : C ⟶ nerve B) (N : Set (C _⦋0⦌))

/-- A simplex lies over the vertices when its last vertex does. -/
theorem mem_fullSubcomplex_of_last (hN : ∀ {c c' : C _⦋0⦌}, SSet.Edge c c' → c' ∈ N → c ∈ N)
    {n : SimplexCategoryᵒᵖ} (x : C.obj n) (h : vertexOf x (Fin.last _) ∈ N) :
    x ∈ (fullSubcomplex C N).obj n := by
  intro v
  have e : C.map v.op x = vertexOf x (v.toOrderHom 0) := by
    refine congrArg (fun w : (⦋0⦌ : SimplexCategory) ⟶ n.unop => C.map w.op x) ?_
    exact SimplexCategory.eq_const_of_zero v
  rw [e]
  exact hN (edgeOf x _ _ (Fin.le_last _)) h

/-- **A lift of a map to a nerve extends by terminal objects.** -/
theorem exists_extension_of_terminal
    (hN : ∀ {c c' : C _⦋0⦌}, SSet.Edge c c' → c' ∈ N → c ∈ N)
    (G₀ : (fullSubcomplex C N : SSet.{u + 1}) ⟶ nerve E)
    (hG₀ : G₀ ≫ nerveMap P = (fullSubcomplex C N).ι ≫ H)
    (hT : ∀ c, c ∉ N → ∃ x : E, P.obj x = nerveEquiv (H.app _ c) ∧
      ∀ y : E, Function.Bijective (P.map : (y ⟶ x) → _)) :
    ∃ G : C ⟶ nerve E, G ≫ nerveMap P = H ∧ (fullSubcomplex C N).ι ≫ G = G₀ := by
  classical
  let A := fullSubcomplex C N
  have hmem : ∀ {c : C _⦋0⦌}, c ∈ N → c ∈ A.obj (op ⦋0⦌) := fun {c} hc =>
    mem_fullSubcomplex_of_last N hN c (by rwa [show Fin.last _ = 0 from rfl, vertexOf_zero_self])
  have hmem₁ : ∀ {c c' : C _⦋0⦌} (e : SSet.Edge c c'), c' ∈ N → e.edge ∈ A.obj (op ⦋1⦌) :=
    fun {c c'} e hc => mem_fullSubcomplex_of_last N hN _ (by rwa [vertexOf_edge_last])
  have hend : ∀ {c c' : C _⦋0⦌} (e : SSet.Edge c c'), e.edge ∈ A.obj (op ⦋1⦌) → c' ∈ N :=
    fun {c c'} e he => e.tgt_eq ▸ he (SimplexCategory.δ 0)
  have hobj : ∀ c, ∃ x : E, P.obj x = nerveEquiv (H.app _ c) ∧
      (∀ hc : c ∈ N, x = nerveEquiv (G₀.app _ ⟨c, hmem hc⟩)) ∧
      (c ∉ N → ∀ y : E, Function.Bijective (P.map : (y ⟶ x) → _)) := by
    intro c
    by_cases hc : c ∈ N
    · refine ⟨nerveEquiv (G₀.app _ ⟨c, hmem hc⟩), ?_, fun _ => rfl, fun h => absurd hc h⟩
      exact congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ (op ⦋0⦌))
        ⟨c, hmem hc⟩)
    · obtain ⟨x, hx, hx'⟩ := hT c hc
      exact ⟨x, hx, fun h => absurd h hc, fun _ => hx'⟩
  choose x hx hxA hxT using hobj
  have hP : ∀ {a b : E} (m : a ⟶ b), (nerveMap P).app (op ⦋1⦌) (ComposableArrows.mk₁ m) =
      ComposableArrows.mk₁ (P.map m) := fun m =>
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hmap : ∀ {c c' : C _⦋0⦌} (e : SSet.Edge c c'), ∃ m : x c ⟶ x c',
      (ComposableArrows.mk₁ (P.map m) = H.app _ e.edge ∧
        ∀ he : e.edge ∈ A.obj (op ⦋1⦌), ComposableArrows.mk₁ m = G₀.app _ ⟨e.edge, he⟩) ∧
      ∀ m' : x c ⟶ x c', ComposableArrows.mk₁ (P.map m') = H.app _ e.edge →
        (∀ he : e.edge ∈ A.obj (op ⦋1⦌), ComposableArrows.mk₁ m' = G₀.app _ ⟨e.edge, he⟩) →
          m' = m := by
    intro c c' e
    by_cases hc : c' ∈ N
    · have he := hmem₁ e hc
      obtain ⟨m, hm⟩ := exists_mk₁_eq (G₀.app _ ⟨e.edge, he⟩) (a := x c) (b := x c')
        ((hxA c (hN e hc)).trans (congrArg nerveEquiv
          (app_eq_of_δ_eq G₀ (i := 1) (z := ⟨e.edge, he⟩) (c := ⟨c, hmem (hN e hc)⟩)
            (Subtype.ext e.src_eq))))
        ((hxA c' hc).trans (congrArg nerveEquiv
          (app_eq_of_δ_eq G₀ (i := 0) (z := ⟨e.edge, he⟩) (c := ⟨c', hmem hc⟩)
            (Subtype.ext e.tgt_eq))))
      refine ⟨m, ⟨?_, fun _ => hm⟩, fun m' _ h => eq_of_mk₁_eq ((h he).trans hm.symm)⟩
      rw [← hP, hm]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ (op ⦋1⦌)) ⟨e.edge, he⟩
    · obtain ⟨f, hf⟩ := exists_mk₁_eq (H.app _ e.edge) (a := P.obj (x c)) (b := P.obj (x c'))
        ((hx c).trans (congrArg nerveEquiv (app_eq_of_δ_eq H e.src_eq)))
        ((hx c').trans (congrArg nerveEquiv (app_eq_of_δ_eq H e.tgt_eq)))
      obtain ⟨m, rfl⟩ := (hxT c' hc (x c)).2 f
      exact ⟨m, ⟨hf, fun he => absurd (hend e he) hc⟩, fun m' h _ =>
        (hxT c' hc (x c)).1 (eq_of_mk₁_eq (h.trans hf.symm))⟩
  choose χ hχ hχu using @hmap
  have hid : ∀ c, χ (Edge.id c) = 𝟙 (x c) := by
    intro c
    refine (hχu _ _ ?_ fun he => ?_).symm
    · rw [P.map_id]
      exact mk₁_id_eq H c (hx c)
    · exact mk₁_id_eq G₀ ⟨c, hmem (hend _ he)⟩ (hxA c (hend _ he))
  have hcomp : ∀ {a b c : C _⦋0⦌} {p : SSet.Edge a b} {q : SSet.Edge b c} {r : SSet.Edge a c},
      SSet.Edge.CompStruct p q r → χ p ≫ χ q = χ r := by
    intro a b c p q r t
    refine hχu _ _ ?_ fun he => ?_
    · rw [P.map_comp, ← t.d₁]
      exact mk₁_comp_eq H t.simplex ((hχ p).1.trans (congrArg _ t.d₂.symm))
        ((hχ q).1.trans (congrArg _ t.d₀.symm))
    · have hc := hend _ he
      have ht : t.simplex ∈ A.obj (op ⦋2⦌) := by
        refine mem_fullSubcomplex_of_last N hN _ ?_
        have e := vertexOf_map (SimplexCategory.δ 1).op t.simplex (Fin.last 1)
        rw [show C.map (SimplexCategory.δ 1).op t.simplex = r.edge from t.d₁,
          vertexOf_edge_last] at e
        exact e ▸ hc
      exact (mk₁_comp_eq G₀ ⟨t.simplex, ht⟩
        (((hχ p).2 (hmem₁ p (hN q hc))).trans (congrArg _ (Subtype.ext t.d₂.symm)))
        (((hχ q).2 (hmem₁ q hc)).trans (congrArg _ (Subtype.ext t.d₀.symm)))).trans
          (congrArg _ (Subtype.ext t.d₁))
  refine ⟨nerveLift x χ hid hcomp, hom_ext_of_app_one fun z => ?_, hom_ext_of_app_one fun z => ?_⟩
  · exact (congrArg ((nerveMap P).app (op ⦋1⦌))
      (nerveLift_app_edge x χ hid hcomp (SSet.Edge.mk z rfl rfl))).trans
        ((hP _).trans (hχ (SSet.Edge.mk z rfl rfl)).1)
  · exact (nerveLift_app_edge x χ hid hcomp (SSet.Edge.mk z.1 rfl rfl)).trans
      ((hχ (SSet.Edge.mk z.1 rfl rfl)).2 z.2)

end SatakeTheory

end
