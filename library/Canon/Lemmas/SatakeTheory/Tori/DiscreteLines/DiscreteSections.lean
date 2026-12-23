import Canon.Lemmas.InfinityCat.LeftStraighten.ContractibleFibres
import Canon.Lemmas.InfinityCat.RelativeAdjoint.PrismExtension
import Canon.Lemmas.InfinityCat.UpwardClosed
import Canon.Lemmas.SSet.DiscreteOfNullSpheres

/-!
# Sections of left fibrations with discrete fibres

Two sections of a left fibration whose fibres have no higher homotopy groups are homotopic as soon
as their values are joined in all fibres: the vertices joined to the first section form a left
fibration with contractible fibres.

## Main definitions and results

* `SatakeTheory.Tori.IsVerticallyJoined p x y`: `x` and `y` are joined by an edge of a fibre.
* `SatakeTheory.Tori.exists_section_homotopy`: the statement.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat hiding fullSubcomplex const_app_vertex

namespace SatakeTheory.Tori

variable {E K : SSet.{u}} {p : E ⟶ K}

variable (p) in
/-- There is an edge in a fibre from `x` to `y`. -/
def IsVerticallyJoined (x y : E _⦋0⦌) : Prop :=
  ∃ e : Edge x y, p.app _ e.edge = K.σ 0 (p.app _ x)

/-- A vertex is joined to itself. -/
theorem IsVerticallyJoined.refl (x : E _⦋0⦌) : IsVerticallyJoined p x x :=
  ⟨Edge.id x, σ_naturality_apply p 0 x⟩

variable (hp : leftFibrations p)

include hp

/-- Two edges out of a vertex over a triangle are joined by an edge over its last face. -/
theorem exists_edge_of_span {x y z : E _⦋0⦌} (a : Edge x y) (b : Edge x z) (σ : K _⦋2⦌)
    (ha : K.δ 2 σ = p.app _ a.edge) (hb : K.δ 1 σ = p.app _ b.edge) :
    ∃ c : Edge y z, p.app _ c.edge = K.δ 0 σ := by
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hp.exists_triangle a.edge b.edge σ (a.src_eq.trans b.src_eq.symm)
    ha hb
  refine ⟨Edge.mk (E.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (E.δ 0) hτ₂).trans a.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (E.δ 0) hτ₁).trans b.tgt_eq)), ?_⟩
  exact (δ_naturality_apply p 0 τ).trans (congrArg _ hτ)

/-- The vertices joined to a section contain the targets of their edges. -/
theorem isVerticallyJoined_of_edge {m : K ⟶ E} (hm : m ≫ p = 𝟙 K) {x y : E _⦋0⦌} (a : Edge x y)
    (h : IsVerticallyJoined p x (m.app _ (p.app _ x))) :
    IsVerticallyJoined p y (m.app _ (p.app _ y)) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨c, hc⟩ := exists_edge_of_span hp l a (K.σ 0 (p.app _ a.edge))
    (by
      rw [hl, ← (a.map p).src_eq]
      exact δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _)
    (δ_comp_σ_succ_apply (0 : Fin 2) _)
  replace hc := hc.trans (δ_comp_σ_self_apply (0 : Fin 2) _)
  obtain ⟨d, hd⟩ := exists_edge_of_span hp c ((a.map p).map m) (K.σ 1 (p.app _ a.edge))
    ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans hc.symm)
    ((δ_comp_σ_self_apply (1 : Fin 2) _).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hm _) _).symm)
  refine ⟨d, hd.trans ?_⟩
  rw [← (a.map p).tgt_eq]
  exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _

/-- Vertices to which a vertex is joined are joined. -/
theorem isVerticallyJoined_of_span {x y z : E _⦋0⦌} (a : IsVerticallyJoined p x y)
    (b : IsVerticallyJoined p x z) : IsVerticallyJoined p y z := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain ⟨c, hc⟩ := exists_edge_of_span hp a b (K.σ 0 (p.app _ a.edge))
    ((δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
      ((congrArg (K.σ 0) (a.map p).src_eq).trans ha.symm))
    ((δ_comp_σ_succ_apply (0 : Fin 2) _).trans (ha.trans hb.symm))
  refine ⟨c, hc.trans ((δ_comp_σ_self_apply (0 : Fin 2) _).trans (ha.trans (congrArg (K.σ 0) ?_)))⟩
  exact ((δ_comp_σ_self_apply (0 : Fin 1) _).symm.trans (congrArg (K.δ 0) ha.symm)).trans
    (a.map p).tgt_eq

/-- **Sections of a left fibration with discrete fibres are homotopic** when their values are joined
in all fibres. -/
theorem exists_section_homotopy
    (hfill : ∀ (v : K _⦋0⦌) (n : ℕ) (u : (∂Δ[n + 2] : SSet.{u}) ⟶ E), u ≫ p = SSet.const v →
      ∃ w : Δ[n + 2] ⟶ E, ∂Δ[n + 2].ι ≫ w = u ∧ w ≫ p = SSet.const v)
    {m m' : K ⟶ E} (hm : m ≫ p = 𝟙 K) (hm' : m' ≫ p = 𝟙 K)
    (h : ∀ v : K _⦋0⦌, IsVerticallyJoined p (m'.app _ v) (m.app _ v)) :
    ∃ H : K ⊗ Δ[1] ⟶ E, H ≫ p = fst _ _ ∧ ι₀ ≫ H = m ∧ ι₁ ≫ H = m' := by
  let S : Set (E _⦋0⦌) := {x | IsVerticallyJoined p x (m.app _ (p.app _ x))}
  have happ : ∀ {l : K ⟶ E}, l ≫ p = 𝟙 K → ∀ v : K _⦋0⦌, p.app _ (l.app _ v) = v := fun hl v =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) v
  let q : (fullSubcomplex E S : SSet.{u}) ⟶ K := (fullSubcomplex E S).ι ≫ p
  have hq : leftFibrations q := MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (leftFibrations_fullSubcomplex_ι S fun _ _ a hx => isVerticallyJoined_of_edge hp hm a hx) hp
  have hmS : ∀ v : K _⦋0⦌, m.app _ v ∈ S := fun v =>
    (congrArg (fun w => IsVerticallyJoined p (m.app _ v) (m.app _ w)) (happ hm v)).mpr (.refl _)
  have hmS' : ∀ v : K _⦋0⦌, m'.app _ v ∈ S := fun v =>
    (congrArg (fun w => IsVerticallyJoined p (m'.app _ v) (m.app _ w)) (happ hm' v)).mpr (h v)
  have hS : ∀ x : (fullSubcomplex E S : SSet.{u}) _⦋0⦌, IsVerticallyJoined p x.1
      (m.app _ (p.app _ x.1)) := fun x => (vertex_mem_fullSubcomplex_iff (P := S) _).1 x.2
  -- the fibres are contractible
  have key := hq.rlp_monomorphisms_of_fibres fun t n u hu => by
    have hv : ∀ x, p.app _ (u.app _ x).1 = t := fun x =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app hu (op ⦋0⦌)) x).trans (const_app_vertex _ _)
    match n, u, hu with
    | 0, u, hu =>
      refine ⟨SSet.const ⟨m.app _ t, (vertex_mem_fullSubcomplex_iff _).2 (hmS t)⟩,
        SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
          (z.2 fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim, ?_⟩
      exact (const_comp _ _).trans (congrArg SSet.const (happ hm t))
    | n + 1, u, hu =>
      obtain ⟨w, hw, hwp⟩ : ∃ w : Δ[n + 1] ⟶ E, ∂Δ[n + 1].ι ≫ w = u ≫ (fullSubcomplex E S).ι ∧
          w ≫ p = SSet.const t := by
        match n, u, hu with
        | 0, u, hu =>
          have hj : ∀ x, IsVerticallyJoined p (m.app _ t) (u.app _ x).1 := fun x =>
            isVerticallyJoined_of_span hp ((congrArg (fun w => IsVerticallyJoined p (u.app _ x).1
              (m.app _ w)) (hv x)).mp (hS _)) (.refl _)
          obtain ⟨e, he⟩ := isVerticallyJoined_of_span hp (hj (Eventual.endVertex 0))
            (hj (Eventual.endVertex 1))
          refine ⟨e.toMap, exists_extension_boundary_one (u ≫ (fullSubcomplex E S).ι) e, ?_⟩
          rw [Edge.toMap, yonedaEquiv_symm_comp, he]
          exact yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ((congrArg (K.σ 0)
            (hv _)).trans (const_app_edge t (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm))
        | n + 1, u, hu => exact hfill t n (u ≫ (fullSubcomplex E S).ι) hu
      have hr : ∀ y, w.app _ y ∈ S := fun y => by
        have hy : y ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
          rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]
          exact Set.mem_univ _
        exact (congrArg (fun f : (∂Δ[n + 1] : SSet.{u}) ⟶ E => f.app _ ⟨y, hy⟩ ∈ S) hw).mpr (hS _)
      have hl := Subcomplex.lift_ι w (range_le_fullSubcomplex _ hr)
      exact ⟨Subcomplex.lift w (range_le_fullSubcomplex _ hr),
        (cancel_mono (fullSubcomplex E S).ι).1 ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) hl).trans hw)), (congrArg (· ≫ p) hl).trans hwp⟩
  let a : K ⟶ (fullSubcomplex E S : SSet.{u}) :=
    Subcomplex.lift m (range_le_fullSubcomplex _ hmS)
  let b : K ⟶ (fullSubcomplex E S : SSet.{u}) :=
    Subcomplex.lift m' (range_le_fullSubcomplex _ hmS')
  have ha : a ≫ (fullSubcomplex E S).ι = m := Subcomplex.lift_ι _ _
  have hb : b ≫ (fullSubcomplex E S).ι = m' := Subcomplex.lift_ι _ _
  obtain ⟨G, hG, hGa, hGb⟩ := exists_boundaryOne_family (π := q) a b (fst K Δ[1])
    (by rw [ι₀_fst, ← Category.assoc, ha, hm]) (by rw [ι₁_fst, ← Category.assoc, hb, hm'])
  have : Mono (K ◁ ∂Δ[1].ι) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (mono_iff_injective _).2 fun a b h =>
      Prod.ext (congrArg Prod.fst h :) (Subtype.ext (congrArg Prod.snd h :))
  have := key (K ◁ ∂Δ[1].ι) (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq G (K ◁ ∂Δ[1].ι) q (fst K Δ[1]) := ⟨hG⟩
  obtain ⟨h₀, h₁⟩ := ends_of_boundaryOne sq.fac_left hGa hGb
  refine ⟨sq.lift ≫ (fullSubcomplex E S).ι, ?_, ?_, ?_⟩
  · rw [Category.assoc]
    exact sq.fac_right
  · rw [← Category.assoc, h₀, ha]
  · rw [← Category.assoc, h₁, hb]

end SatakeTheory.Tori
