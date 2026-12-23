import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.PathLift
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.EdgesBetweenMap
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.EdgeComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Fibrewise

/-!
# Fully faithful maps of complete Segal spaces

A map of discretely fibrant Segal spaces which is a weak equivalence on the edges between any two
objects reflects invertible edges. If the spaces are complete and it meets every component of
objects, it is a levelwise weak equivalence: the invertible edges are then the objects.

## Main results

* `Canon.SimplicialSpace.isWeakEquivalence_app_of_fullyFaithful`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

universe u

namespace Canon.SimplicialSpace

variable {X Y : SimplicialSpace.{u}}

/-- The ends of the edges of a discretely fibrant simplicial space form a Kan fibration. -/
theorem IsDiscretelyFibrant.fibration_edgeEnds (hF : X.IsDiscretelyFibrant) :
    Fibration (edgeEnds X) := by
  have := hF (∂Δ[1] : SSet.Subcomplex.{u} Δ[1]).ι inferInstance
  rw [SSet.modelCategoryQuillen.fibration_iff] at this ⊢
  exact (J.rlp.arrow_mk_iso_iff (Arrow.isoMk (evalStd ⦋1⦌ X)
    (@asIso _ _ _ _ (boundaryEval X) (isIso_boundaryEval X))
    (precomp_boundary_eval X).symm)).1 this

private theorem mem_ofSimplex_vertex_iff {S : SSet.{u}} (a : S _⦋0⦌) {l : SimplexCategoryᵒᵖ}
    (σ : S.obj l) :
    σ ∈ (SSet.Subcomplex.ofSimplex a).obj l ↔
      σ = S.map (SimplexCategory.const l.unop ⦋0⦌ 0).op a := by
  rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact congrArg (fun g : l.unop ⟶ ⦋0⦌ ↦ S.map g.op a) (Subsingleton.elim _ _)
  · exact fun h ↦ ⟨SimplexCategory.const _ _ 0, h.symm⟩

/-- The edges between two objects are the fibre of the ends. -/
theorem isPullback_edgesBetween (x y : (X _⦋0⦌) _⦋0⦌) :
    IsPullback (edgesBetween x y).ι (SSet.stdSimplex.isTerminalObj₀.from _) (edgeEnds X)
      (SSet.const (X := Δ[0]) (show (X _⦋0⦌ ⊗ X _⦋0⦌) _⦋0⦌ from (y, x))) := by
  refine IsPullback.of_forall_isPullback_app fun l ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext e
    exact Prod.ext ((mem_ofSimplex_vertex_iff _ _).1 e.2.2)
      ((mem_ofSimplex_vertex_iff _ _).1 e.2.1)
  · exact fun e e' h ↦ Subtype.ext h.1
  · intro e t h
    exact ⟨⟨e, (mem_ofSimplex_vertex_iff _ _).2 (congrArg Prod.snd h),
      (mem_ofSimplex_vertex_iff _ _).2 (congrArg Prod.fst h)⟩, rfl,
      SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩

theorem edgesBetween_ι_face_zero (x y : (X _⦋0⦌) _⦋0⦌) :
    (edgesBetween x y).ι ≫ X.face₁ 0 = SSet.const y :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun e ↦ (mem_ofSimplex_vertex_iff _ _).1 e.2.2

theorem edgesBetween_ι_face_one (x y : (X _⦋0⦌) _⦋0⦌) :
    (edgesBetween x y).ι ≫ X.face₁ 1 = SSet.const x :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun e ↦ (mem_ofSimplex_vertex_iff _ _).1 e.2.1

/-- An edge lies among the edges between its ends. -/
theorem mem_edgesBetween {x y : (X _⦋0⦌) _⦋0⦌} {e : (X _⦋1⦌) _⦋0⦌}
    (hx : (X.face₁ 1).app _ e = x) (hy : (X.face₁ 0).app _ e = y) :
    e ∈ (edgesBetween x y).obj (op ⦋0⦌) :=
  ⟨hx ▸ SSet.Subcomplex.mem_ofSimplex_obj _, hy ▸ SSet.Subcomplex.mem_ofSimplex_obj _⟩

theorem IsDiscretelyFibrant.kanComplex_edgesBetween (hF : X.IsDiscretelyFibrant)
    (x y : (X _⦋0⦌) _⦋0⦌) : SSet.KanComplex (edgesBetween x y : SSet.{u}) := by
  have := hF.fibration_edgeEnds
  have := kanComplex_point
  have : Fibration (SSet.stdSimplex.isTerminalObj₀.from (edgesBetween x y : SSet.{u})) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.of_isPullback
      (isPullback_edgesBetween x y) ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))
  exact isFibrant_of_fibration (SSet.stdSimplex.isTerminalObj₀.from (edgesBetween x y : SSet.{u}))

/-- In a Segal space triangles whose short edges lie in the same components of edges between
their ends have long edges in the same component. -/
theorem π₀_mk_longEdge_eq (hF : X.IsDiscretelyFibrant) (hX : X.IsSegalSpace)
    {x y z : (X _⦋0⦌) _⦋0⦌} {a a' : (edgesBetween x y : SSet.{u}) _⦋0⦌}
    {b b' : (edgesBetween y z : SSet.{u}) _⦋0⦌} (haa : SSet.π₀.mk a = SSet.π₀.mk a')
    (hbb : SSet.π₀.mk b = SSet.π₀.mk b') (s s' : (X _⦋2⦌) _⦋0⦌)
    (ha : (X.face₂ 2).app _ s = a.1) (hb : (X.face₂ 0).app _ s = b.1)
    (ha' : (X.face₂ 2).app _ s' = a'.1) (hb' : (X.face₂ 0).app _ s' = b'.1) :
    ∃ c c' : (edgesBetween x z : SSet.{u}) _⦋0⦌, c.1 = (X.face₂ 1).app _ s ∧
      c'.1 = (X.face₂ 1).app _ s' ∧ SSet.π₀.mk c = SSet.π₀.mk c' := by
  let A : SSet.{u} := edgesBetween x y
  let B : SSet.{u} := edgesBetween y z
  have := hF.kanComplex_edgesBetween x y
  have := hF.kanComplex_edgesBetween y z
  let φ : A ⊗ B ⟶ pullback (X.face₁ 0) (X.face₁ 1) :=
    pullback.lift (fst A B ≫ (edgesBetween x y).ι) (snd A B ≫ (edgesBetween y z).ι) (by
      rw [Category.assoc, Category.assoc, edgesBetween_ι_face_zero, edgesBetween_ι_face_one,
        SSet.comp_const, SSet.comp_const])
  let q := pullback.lift (X.face₂ 2) (X.face₂ 0) δ_two_δ_zero
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.fst φ q) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback φ q).flip
      (hF.isStrictSegal hX).triangle
  have h₂ : pullback.snd φ q ≫ X.face₂ 2 =
      pullback.fst φ q ≫ fst A B ≫ (edgesBetween x y).ι := by
    simpa [φ, q] using ((pullback.condition (f := φ) (g := q)).symm =≫ pullback.fst _ _)
  have h₀ : pullback.snd φ q ≫ X.face₂ 0 =
      pullback.fst φ q ≫ snd A B ≫ (edgesBetween y z).ι := by
    simpa [φ, q] using ((pullback.condition (f := φ) (g := q)).symm =≫ pullback.snd _ _)
  let long := (isPullback_edgesBetween x z).lift (pullback.snd φ q ≫ X.face₂ 1)
    (SSet.stdSimplex.isTerminalObj₀.from _) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst]
        change pullback.snd φ q ≫ X.face₂ 1 ≫ X.face₁ 0 = _
        rw [δ_one_δ_zero, reassoc_of% h₀, edgesBetween_ι_face_zero, SSet.comp_const,
          SSet.comp_const]
        exact SSet.hom_ext fun _ ↦ rfl
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd]
        change pullback.snd φ q ≫ X.face₂ 1 ≫ X.face₁ 1 = _
        rw [← δ_two_δ_one, reassoc_of% h₂, edgesBetween_ι_face_one, SSet.comp_const,
          SSet.comp_const]
        exact SSet.hom_ext fun _ ↦ rfl)
  have point : ∀ (a : A _⦋0⦌) (b : B _⦋0⦌) (s : (X _⦋2⦌) _⦋0⦌),
      (X.face₂ 2).app _ s = a.1 → (X.face₂ 0).app _ s = b.1 →
      ∃ t : (pullback φ q) _⦋0⦌, (pullback.fst φ q).app _ t = (a, b) ∧
        (long.app _ t).1 = (X.face₂ 1).app _ s := by
    intro a b s h2 h0
    let t : (Δ[0] : SSet.{u}) ⟶ pullback φ q := pullback.lift
      (lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b)) (SSet.yonedaEquiv.symm s) (by
        apply pullback.hom_ext <;>
          simp only [φ, q, Category.assoc, pullback.lift_fst, pullback.lift_snd,
            CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc] <;>
          rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
        exacts [congrArg _ h2.symm, congrArg _ h0.symm])
    refine ⟨SSet.yonedaEquiv t, ?_, ?_⟩
    · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
      exact Prod.ext (SSet.yonedaEquiv.apply_symm_apply a) (SSet.yonedaEquiv.apply_symm_apply b)
    · change (long ≫ (edgesBetween x z).ι).app _ (SSet.yonedaEquiv t) = _
      rw [IsPullback.lift_fst, ← SSet.yonedaEquiv_comp, pullback.lift_snd_assoc,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  obtain ⟨t, ht, hts⟩ := point a b s ha hb
  obtain ⟨t', ht', hts'⟩ := point a' b' s' ha' hb'
  refine ⟨long.app _ t, long.app _ t', hts, hts', ?_⟩
  have hab : SSet.π₀.mk (X := A ⊗ B) (a, b) = SSet.π₀.mk (X := A ⊗ B) (a', b') := by
    obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq haa
    obtain ⟨E'⟩ := nonempty_edge_of_π₀_mk_eq hbb
    exact SSet.π₀.sound (SSet.Edge.mk (X := A ⊗ B) (E.edge, E'.edge)
      (Prod.ext E.src_eq E'.src_eq) (Prod.ext E.tgt_eq E'.tgt_eq))
  have : SSet.π₀.mk t = SSet.π₀.mk t' := (mapπ₀_bijective_of_rlp _ hq).1 (by
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ht, ht', hab])
  exact (SSet.mapπ₀_mk long t).symm.trans ((congrArg (SSet.mapπ₀ long) this).trans
    (SSet.mapπ₀_mk long t'))

/-- Invertibility depends only on the component. -/
theorem IsInvertibleEdge.of_π₀_eq {e g : (X _⦋1⦌) _⦋0⦌} (h : X.IsInvertibleEdge g)
    (he : SSet.π₀.mk g = SSet.π₀.mk e) : X.IsInvertibleEdge e :=
  ⟨let ⟨s, z, hs, hz⟩ := h.1; ⟨s, z, hs.trans he, hz⟩,
    let ⟨t, z, ht, hz⟩ := h.2; ⟨t, z, ht.trans he, hz⟩⟩

variable (hF : X.IsDiscretelyFibrant) (hG : Y.IsDiscretelyFibrant) {f : X ⟶ Y}
  (hff : ∀ x y : (X _⦋0⦌) _⦋0⦌, IsWeakEquivalence (edgesBetweenMap f x y))

include hF hG hff

/-- A triangle over images of two composable edges, with short edges in their components, gives
one on them whose long edge lies in the component of an edge over its long edge. -/
private theorem exists_triangle_of_map (hX : X.IsSegalSpace) (hY : Y.IsSegalSpace)
    {x y z : (X _⦋0⦌) _⦋0⦌} (a : (edgesBetween x y : SSet.{u}) _⦋0⦌)
    (b : (edgesBetween y z : SSet.{u}) _⦋0⦌) (c : (edgesBetween x z : SSet.{u}) _⦋0⦌)
    {a' : (edgesBetween _ _ : SSet.{u}) _⦋0⦌} {b' : (edgesBetween _ _ : SSet.{u}) _⦋0⦌}
    (ha : SSet.π₀.mk ((edgesBetweenMap f x y).app _ a) = SSet.π₀.mk a')
    (hb : SSet.π₀.mk ((edgesBetweenMap f y z).app _ b) = SSet.π₀.mk b')
    (t : (Y _⦋2⦌) _⦋0⦌) (h₂ : (Y.face₂ 2).app _ t = a'.1) (h₀ : (Y.face₂ 0).app _ t = b'.1)
    (h₁ : (Y.face₂ 1).app _ t = ((edgesBetweenMap f x z).app _ c).1) :
    ∃ s : (X _⦋2⦌) _⦋0⦌, (X.face₂ 2).app _ s = a.1 ∧ (X.face₂ 0).app _ s = b.1 ∧
      SSet.π₀.mk ((X.face₂ 1).app _ s) = SSet.π₀.mk c.1 := by
  let v : (Δ[0] : SSet.{u}) ⟶ pullback (X.face₁ 0) (X.face₁ 1) :=
    pullback.lift (SSet.yonedaEquiv.symm a ≫ (edgesBetween x y).ι)
      (SSet.yonedaEquiv.symm b ≫ (edgesBetween y z).ι) (by
        rw [Category.assoc, Category.assoc, edgesBetween_ι_face_zero, edgesBetween_ι_face_one,
          SSet.comp_const, SSet.comp_const])
  obtain ⟨s, hs⟩ := surjective_app_zero_of_rlp (hF.isStrictSegal hX).triangle
    (SSet.yonedaEquiv v)
  have hs₂ : (X.face₂ 2).app _ s = a.1 := by
    have := congrArg ((pullback.fst (X.face₁ 0) (X.face₁ 1)).app _) hs
    rwa [← NatTrans.comp_app_apply, pullback.lift_fst, ← SSet.yonedaEquiv_comp,
      pullback.lift_fst, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
  have hs₀ : (X.face₂ 0).app _ s = b.1 := by
    have := congrArg ((pullback.snd (X.face₁ 0) (X.face₁ 1)).app _) hs
    rwa [← NatTrans.comp_app_apply, pullback.lift_snd, ← SSet.yonedaEquiv_comp,
      pullback.lift_snd, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
  have nat : ∀ i : Fin 3, (Y.face₂ i).app _ ((f.app _).app _ s) =
      (f.app _).app _ ((X.face₂ i).app _ s) := fun i ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (SimplexCategory.δ i).op) _)
      s).symm
  obtain ⟨d, d', hd, hd', hdd⟩ := π₀_mk_longEdge_eq hG hY ha hb ((f.app _).app _ s) t
    ((nat 2).trans (congrArg _ hs₂)) ((nat 0).trans (congrArg _ hs₀)) h₂ h₀
  have ends : ∀ (i j : Fin 2) (k : Fin 3), X.face₂ 1 ≫ X.face₁ i = X.face₂ k ≫ X.face₁ j →
      (X.face₁ i).app _ ((X.face₂ 1).app _ s) = (X.face₁ j).app _ ((X.face₂ k).app _ s) :=
    fun i j k h ↦ ConcreteCategory.congr_hom (NatTrans.congr_app h _) s
  let l : (edgesBetween x z : SSet.{u}) _⦋0⦌ := ⟨(X.face₂ 1).app _ s, mem_edgesBetween
    ((ends 1 1 2 δ_two_δ_one.symm).trans ((congrArg _ hs₂).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (edgesBetween_ι_face_one x y) _) a).trans
        (by rw [SSet.const_app]; simp))))
    ((ends 0 0 0 δ_one_δ_zero).trans ((congrArg _ hs₀).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (edgesBetween_ι_face_zero y z) _) b).trans
        (by rw [SSet.const_app]; simp))))⟩
  have hl : (edgesBetweenMap f x z).app _ l = d := Subtype.ext ((nat 1).symm.trans hd.symm)
  have hc : (edgesBetweenMap f x z).app _ c = d' := Subtype.ext (h₁.symm.trans hd'.symm)
  have hlc : SSet.π₀.mk l = SSet.π₀.mk c := (hff x z).bijective_mapπ₀.1 (by
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hl, hc, hdd])
  exact ⟨s, hs₂, hs₀, (SSet.mapπ₀_mk (edgesBetween x z).ι l).symm.trans
    ((congrArg (SSet.mapπ₀ (edgesBetween x z).ι) hlc).trans (SSet.mapπ₀_mk _ c))⟩

/-- A fully faithful map reflects invertible edges. -/
theorem isInvertibleEdge_of_map (hX : X.IsSegalSpace) (hY : Y.IsSegalSpace)
    {e : (X _⦋1⦌) _⦋0⦌} (h : Y.IsInvertibleEdge ((f.app _).app _ e)) :
    X.IsInvertibleEdge e := by
  let x := (X.face₁ 1).app _ e
  let y := (X.face₁ 0).app _ e
  let a : (edgesBetween x y : SSet.{u}) _⦋0⦌ := ⟨e, mem_edgesBetween rfl rfl⟩
  have deg : ∀ w : (X _⦋0⦌) _⦋0⦌, X.deg₀.app _ w ∈ (edgesBetween w w).obj (op ⦋0⦌) := fun w ↦
    mem_edgesBetween (ConcreteCategory.congr_hom (NatTrans.congr_app σ_δ_one _) w)
      (ConcreteCategory.congr_hom (NatTrans.congr_app σ_δ_zero _) w)
  let fe := SSet.yonedaEquiv.symm ((f.app _).app _ e)
  obtain ⟨⟨s, z, hs, hz⟩, t, z', ht, hz'⟩ := ((hG.isStrictSegal hY).isInvertibleEdge_iff fe).1
    (by rwa [Equiv.apply_symm_apply])
  have el : ∀ {S S' : SSet.{u}} {u : (Δ[0] : SSet.{u}) ⟶ S} {g : S ⟶ S'}
      {r : (Δ[0] : SSet.{u}) ⟶ S'}, u ≫ g = r → g.app _ (SSet.yonedaEquiv u) = SSet.yonedaEquiv r :=
    fun h ↦ (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv h)
  have nat : ∀ i : Fin 2, (Y.face₁ i).app _ ((f.app _).app _ e) =
      (f.app _).app _ ((X.face₁ i).app _ e) := fun i ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (SimplexCategory.δ i).op) _)
      e).symm
  have face : ∀ {i : Fin 2} {k : Fin 3} {j : Fin 2} {l : Fin 3} (w : (Y _⦋2⦌) _⦋0⦌),
      Y.face₂ k ≫ Y.face₁ i = Y.face₂ l ≫ Y.face₁ j →
      (Y.face₁ i).app _ ((Y.face₂ k).app _ w) = (Y.face₁ j).app _ ((Y.face₂ l).app _ w) :=
    fun w h ↦ ConcreteCategory.congr_hom (NatTrans.congr_app h _) w
  have degface : ∀ (w : (Y _⦋0⦌) _⦋0⦌) (i : Fin 2), (Y.face₁ i).app _ (Y.deg₀.app _ w) = w :=
    fun w i ↦ by
      fin_cases i
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app σ_δ_zero _) w
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app σ_δ_one _) w
  have degnat : ∀ w : (X _⦋0⦌) _⦋0⦌, (f.app _).app _ (X.deg₀.app _ w) =
      Y.deg₀.app _ ((f.app _).app _ w) := fun w ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (SimplexCategory.σ 0).op) _) w
  refine ⟨?_, ?_⟩
  · let w := SSet.yonedaEquiv s
    have w₂ : (Y.face₂ 2).app _ w = (f.app _).app _ e := (el hs).trans (Equiv.apply_symm_apply _ _)
    have w₁ : (Y.face₂ 1).app _ w = Y.deg₀.app _ (SSet.yonedaEquiv z) :=
      (el hz).trans (SSet.yonedaEquiv_comp _ _)
    have hzx : SSet.yonedaEquiv z = (f.app _).app _ x := by
      have := face w (δ_two_δ_one (X := Y))
      rw [w₂, w₁, nat, degface] at this
      exact this.symm
    obtain ⟨b, hb⟩ := (hff y x).bijective_mapπ₀.2 (SSet.π₀.mk ⟨(Y.face₂ 0).app _ w,
      mem_edgesBetween
        ((face w (δ_two_δ_zero (X := Y))).symm.trans ((congrArg _ w₂).trans (nat 0)))
        ((face w (δ_one_δ_zero (X := Y))).symm.trans
          ((congrArg _ w₁).trans ((degface _ 0).trans hzx)))⟩)
    obtain ⟨b, rfl⟩ := b.mk_surjective
    rw [SSet.mapπ₀_mk] at hb
    obtain ⟨r, hr₂, -, hr₁⟩ := exists_triangle_of_map hF hG hff hX hY a b
      ⟨_, deg x⟩ (a' := (edgesBetweenMap f x y).app _ a) rfl hb w w₂ rfl
      (w₁.trans ((congrArg _ hzx).trans (degnat x).symm))
    exact ⟨r, x, congrArg SSet.π₀.mk hr₂, hr₁⟩
  · let w := SSet.yonedaEquiv t
    have w₀ : (Y.face₂ 0).app _ w = (f.app _).app _ e := (el ht).trans (Equiv.apply_symm_apply _ _)
    have w₁ : (Y.face₂ 1).app _ w = Y.deg₀.app _ (SSet.yonedaEquiv z') :=
      (el hz').trans (SSet.yonedaEquiv_comp _ _)
    have hzy : SSet.yonedaEquiv z' = (f.app _).app _ y := by
      have := face w (δ_one_δ_zero (X := Y))
      rw [w₀, w₁, nat, degface] at this
      exact this
    obtain ⟨b, hb⟩ := (hff y x).bijective_mapπ₀.2 (SSet.π₀.mk ⟨(Y.face₂ 2).app _ w,
      mem_edgesBetween
        ((face w (δ_two_δ_one (X := Y))).trans ((congrArg _ w₁).trans ((degface _ 1).trans hzy)))
        ((face w (δ_two_δ_zero (X := Y))).trans ((congrArg _ w₀).trans (nat 1)))⟩)
    obtain ⟨b, rfl⟩ := b.mk_surjective
    rw [SSet.mapπ₀_mk] at hb
    obtain ⟨r, -, hr₀, hr₁⟩ := exists_triangle_of_map hF hG hff hX hY b a
      ⟨_, deg y⟩ (b' := (edgesBetweenMap f x y).app _ a) hb rfl w rfl w₀
      (w₁.trans ((congrArg _ hzy).trans (degnat y).symm))
    exact ⟨r, y, congrArg SSet.π₀.mk hr₀, hr₁⟩

/-- The edges of the source are those of the target with ends in the source. -/
theorem isWeakEquivalence_toEdgesOver [SSet.KanComplex (X _⦋0⦌ ⊗ X _⦋0⦌)]
    (w : f.app (op ⦋1⦌) ≫ edgeEnds Y = edgeEnds X ≫ (f.app (op ⦋0⦌) ⊗ₘ f.app (op ⦋0⦌))) :
    IsWeakEquivalence (pullback.lift (f.app (op ⦋1⦌)) (edgeEnds X) w) := by
  let O := pullback.snd (edgeEnds Y) (f.app (op ⦋0⦌) ⊗ₘ f.app (op ⦋0⦌))
  have := hF.fibration_edgeEnds
  have := hG.fibration_edgeEnds
  have : Fibration O := fibration_pullback_snd _ _
  refine IsWeakEquivalence.of_fibres (p := edgeEnds X) (p' := O) (pullback.lift_snd _ _ _) ?_
  rintro ⟨y, x⟩
  let c : (Δ[0] : SSet.{u}) ⟶ X _⦋0⦌ ⊗ X _⦋0⦌ :=
    SSet.const (show (X _⦋0⦌ ⊗ X _⦋0⦌) _⦋0⦌ from (y, x))
  have pX := isPullback_edgesBetween x y
  have pY := isPullback_edgesBetween ((f.app _).app _ x) ((f.app _).app _ y)
  have pO := (IsPullback.of_hasPullback O c).paste_horiz
    (IsPullback.of_hasPullback (edgeEnds Y) (f.app (op ⦋0⦌) ⊗ₘ f.app (op ⦋0⦌)))
  have ec : c ≫ (f.app (op ⦋0⦌) ⊗ₘ f.app (op ⦋0⦌)) =
      SSet.const (show (Y _⦋0⦌ ⊗ Y _⦋0⦌) _⦋0⦌ from
        ((f.app _).app _ y, (f.app _).app _ x)) :=
    SSet.const_comp _ _
  rw [ec] at pO
  let j := pO.isoIsPullback _ _ pY
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso j.hom)).1 ?_
  refine (IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso pX.isoPullback.hom)).1 ?_
  convert hff x y using 1
  refine (cancel_mono (edgesBetween _ _).ι).1 ?_
  rw [edgesBetweenMap_ι]
  simp only [O, c, Category.assoc, j, IsPullback.isoIsPullback_hom_fst, pullback.map,
    pullback.lift_fst_assoc, pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc]

/-- A fully faithful map of complete Segal spaces which meets every component of objects is a
weak equivalence on objects. -/
theorem isWeakEquivalence_app_zero_of_fullyFaithful (hX : X.IsCompleteSegalSpace)
    (hY : Y.IsCompleteSegalSpace)
    (h₀ : ∀ y : (Y _⦋0⦌) _⦋0⦌, ∃ x, SSet.π₀.mk ((f.app (op ⦋0⦌)).app _ x) = SSet.π₀.mk y) :
    IsWeakEquivalence (f.app (op ⦋0⦌)) := by
  let f₀ := f.app (op ⦋0⦌)
  let f₁ := f.app (op ⦋1⦌)
  have := hX.isKan
  have := hY.isKan
  have : SSet.KanComplex (X _⦋0⦌ ⊗ X _⦋0⦌) := kanComplex_tensor
  have : SSet.KanComplex (Y _⦋0⦌ ⊗ X _⦋0⦌) := kanComplex_tensor
  have w : f₁ ≫ edgeEnds Y = edgeEnds X ≫ (f₀ ⊗ₘ f₀) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [edgeEnds, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_fst_assoc,
        CartesianMonoidalCategory.lift_snd_assoc] <;>
      exact (f.naturality _).symm
  let O := pullback (edgeEnds Y) (f₀ ⊗ₘ f₀)
  let γ : X _⦋1⦌ ⟶ O := pullback.lift f₁ (edgeEnds X) w
  have hγ : IsWeakEquivalence γ := isWeakEquivalence_toEdgesOver hF hG hff w
  have := hG.fibration_edgeEnds
  have : Fibration (pullback.snd (edgeEnds Y) (f₀ ⊗ₘ f₀)) := fibration_pullback_snd _ _
  have : SSet.KanComplex O := isFibrant_of_fibration (pullback.snd (edgeEnds Y) (f₀ ⊗ₘ f₀))
  let T : Set (SSet.π₀ O) := {c | SSet.mapπ₀ (pullback.fst _ _) c ∈
    {c | ∃ g, SSet.π₀.mk g = c ∧ Y.IsInvertibleEdge g}}
  have hγ' : ∀ d, (SSet.mapπ₀ γ d ∈ T) ↔
      d ∈ {c | ∃ g, SSet.π₀.mk g = c ∧ X.IsInvertibleEdge g} := by
    intro d
    obtain ⟨e, rfl⟩ := d.mk_surjective
    have key : SSet.mapπ₀ (pullback.fst _ _) (SSet.mapπ₀ γ (SSet.π₀.mk e)) =
        SSet.π₀.mk (f₁.app _ e) := by
      rw [← SSet.mapπ₀_comp_apply, pullback.lift_fst, SSet.mapπ₀_mk]
    constructor
    · rintro ⟨g, hg, hg'⟩
      exact ⟨e, rfl, isInvertibleEdge_of_map hF hG hff hX.toIsSegalSpace hY.toIsSegalSpace
        (hg'.of_π₀_eq (hg.trans key))⟩
    · rintro ⟨g, hg, hg'⟩
      refine ⟨f₁.app _ g, (SSet.mapπ₀_mk f₁ g).symm.trans (Eq.trans ?_ key.symm), hg'.map f⟩
      rw [hg, SSet.mapπ₀_mk]
  let k : (X.invertibleEdges : SSet.{u}) ⟶ (componentsSubcomplex O T : SSet.{u}) :=
    componentsLift T (X.invertibleEdges.ι ≫ γ) fun e ↦ by
      have := (hγ' _).2 (π₀_mk_mem_of_componentsSubcomplex _ e)
      rwa [SSet.mapπ₀_mk] at this
  have hk : IsWeakEquivalence k :=
    isWeakEquivalence_componentsLift hγ (fun c ↦ (hγ' c).symm) (componentsLift_ι _ _ _)
  -- the invertible edges of the target starting at the image of an object
  let e₁ : (Y.invertibleEdges : SSet.{u}) ⟶ Y _⦋0⦌ := Y.invertibleEdges.ι ≫ Y.face₁ 1
  have : Fibration Y.invertibleEdges.ι := fibration_componentsSubcomplex_ι _ _
  have : Fibration (Y.face₁ 1) := (hG.isStrictSegal hY.toIsSegalSpace).fibration_edge 1
  have he₁ : (MorphismProperty.monomorphisms SSet.{u}).rlp e₁ := by
    refine IsWeakEquivalence.rlp_of_fibration ((IsWeakEquivalence.comp_iff_right hY.complete).1 ?_)
    rw [show Y.toInvertibleEdges ≫ e₁ = 𝟙 _ from σ_δ_one]
    exact IsWeakEquivalence.id _
  let P := pullback (Y.invertibleEdges.ι ≫ edgeEnds Y) (𝟙 (Y _⦋0⦌) ⊗ₘ f₀)
  let q : P ⟶ Y _⦋0⦌ ⊗ X _⦋0⦌ := pullback.snd _ _
  let i : P ⟶ (Y.invertibleEdges : SSet.{u}) := pullback.fst _ _
  have hiq : i ≫ Y.invertibleEdges.ι ≫ edgeEnds Y = q ≫ (𝟙 _ ⊗ₘ f₀) := pullback.condition
  let src : P ⟶ X _⦋0⦌ := q ≫ snd _ _
  have sq : IsPullback i src e₁ f₀ := by
    have wsq : i ≫ e₁ = src ≫ f₀ := by
      have := hiq =≫ snd _ _
      simp only [edgeEnds, Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.tensorHom_snd] at this
      exact this
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk wsq (fun c ↦ pullback.lift c.fst
      (lift (c.fst ≫ Y.invertibleEdges.ι ≫ Y.face₁ 0) c.snd) ?_) (fun c ↦ pullback.lift_fst _ _ _)
      (fun c ↦ by simp [src, q]) fun c m hm hm' ↦ ?_)
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp [edgeEnds]
        rfl
      · simp [edgeEnds]
        exact c.condition
    · refine pullback.hom_ext (by simpa [i] using hm)
        (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · have := hiq =≫ fst _ _
        simp only [edgeEnds, Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.tensorHom_fst, Category.comp_id] at this
        rw [pullback.lift_snd, CartesianMonoidalCategory.lift_fst, Category.assoc]
        exact (congrArg (m ≫ ·) this.symm).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hm))
      · simpa [src, q] using hm'
  have hsrc : IsWeakEquivalence src :=
    IsWeakEquivalence.of_rlp (MorphismProperty.of_isPullback sq he₁)
  let sec : X _⦋0⦌ ⟶ P := pullback.lift (f₀ ≫ Y.toInvertibleEdges) (lift f₀ (𝟙 _)) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [edgeEnds]
      exact (congrArg (f₀ ≫ ·) σ_δ_zero).trans (Category.comp_id _)
    · simp [edgeEnds]
      exact (congrArg (f₀ ≫ ·) σ_δ_one).trans (Category.comp_id _))
  have hsec : IsWeakEquivalence sec := by
    refine (IsWeakEquivalence.comp_iff_left hsrc).1 ?_
    rw [show sec ≫ src = 𝟙 _ by simp [sec, src, q]]
    exact IsWeakEquivalence.id _
  have : Fibration (Y.invertibleEdges.ι ≫ edgeEnds Y) := inferInstance
  have : Fibration q := fibration_pullback_snd _ _
  have : Fibration (fst (Y _⦋0⦌) (X _⦋0⦌)) := fibration_fst_of_kanComplex _ _
  let t : P ⟶ Y _⦋0⦌ := q ≫ fst _ _
  have : Fibration t := inferInstance
  -- its base change along the objects is the invertible edges between objects
  let πY : (componentsSubcomplex O T : SSet.{u}) ⟶ (Y.invertibleEdges : SSet.{u}) :=
    componentsLift _ ((componentsSubcomplex O T).ι ≫ pullback.fst _ _) fun e ↦ by
      have h : SSet.mapπ₀ (pullback.fst (edgeEnds Y) (f₀ ⊗ₘ f₀))
          (SSet.π₀.mk ((componentsSubcomplex O T).ι.app _ e)) ∈
          {c | ∃ g, SSet.π₀.mk g = c ∧ Y.IsInvertibleEdge g} :=
        π₀_mk_mem_of_componentsSubcomplex T e
      rwa [SSet.mapπ₀_mk] at h
  have hπY : πY ≫ Y.invertibleEdges.ι = (componentsSubcomplex O T).ι ≫ pullback.fst _ _ :=
    componentsLift_ι _ _ _
  obtain ⟨πX, hπX⟩ : ∃ g : (componentsSubcomplex O T : SSet.{u}) ⟶ X _⦋0⦌ ⊗ X _⦋0⦌,
      g = (componentsSubcomplex O T).ι ≫ pullback.snd _ _ := ⟨_, rfl⟩
  obtain ⟨b, hbi, hbq⟩ : ∃ b : (componentsSubcomplex O T : SSet.{u}) ⟶ P,
      b ≫ pullback.fst _ _ = πY ∧
        b ≫ pullback.snd _ _ = lift (πX ≫ fst _ _ ≫ f₀) (πX ≫ snd _ _) :=
    ⟨pullback.lift πY
    (lift (πX ≫ fst _ _ ≫ f₀) (πX ≫ snd _ _)) (by
      rw [reassoc_of% hπY, pullback.condition]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [hπX]),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hι : ∀ {Z : SSet.{u}} (g : Z ⟶ O) h {W : SSet.{u}} (r : O ⟶ W),
      componentsLift T g h ≫ (componentsSubcomplex O T).ι ≫ r = g ≫ r := fun g h _ r ↦
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ r) (componentsLift_ι _ _ _))
  have pb : IsPullback (πX ≫ fst _ _) b f₀ t := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
      (by simp only [t, q, Category.assoc, reassoc_of% hbq, CartesianMonoidalCategory.lift_fst])
      (fun c ↦ componentsLift T (pullback.lift (c.snd ≫ i ≫ Y.invertibleEdges.ι)
        (lift c.fst (c.snd ≫ src)) ?_) fun x ↦ ?_) (fun c ↦ ?_) (fun c ↦ ?_) fun c m hm hm' ↦ ?_)
    · rw [Category.assoc, Category.assoc, hiq]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simpa [t] using c.condition.symm
      · simp [src]
    · change SSet.mapπ₀ (pullback.fst (edgeEnds Y) (f₀ ⊗ₘ f₀)) (SSet.π₀.mk _) ∈
        {c | ∃ g, SSet.π₀.mk g = c ∧ Y.IsInvertibleEdge g}
      rw [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, pullback.lift_fst]
      exact π₀_mk_mem_of_componentsSubcomplex _ ((c.snd ≫ i).app _ x)
    · simp only [hπX, Category.assoc, hι, pullback.lift_snd_assoc,
        CartesianMonoidalCategory.lift_fst]
    · refine pullback.hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [← cancel_mono Y.invertibleEdges.ι]
        simp only [Category.assoc, reassoc_of% hbi, hπY, hι, pullback.lift_fst, i]
      · simp only [Category.assoc, reassoc_of% hbq, hπX, CartesianMonoidalCategory.lift_fst, hι,
          pullback.lift_snd_assoc, CartesianMonoidalCategory.lift_fst_assoc]
        exact c.condition
      · simp only [Category.assoc, reassoc_of% hbq, hπX, CartesianMonoidalCategory.lift_snd, hι,
          pullback.lift_snd_assoc, src, q]
    · rw [← cancel_mono (componentsSubcomplex O T).ι, componentsLift_ι]
      refine pullback.hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [pullback.lift_fst, ← hm']
        simp only [Category.assoc, i, reassoc_of% hbi, hπY]
      · rw [pullback.lift_snd, CartesianMonoidalCategory.lift_fst, ← hm]
        simp only [hπX, Category.assoc]
      · rw [pullback.lift_snd, CartesianMonoidalCategory.lift_snd, ← hm']
        simp only [src, q, Category.assoc, reassoc_of% hbq, CartesianMonoidalCategory.lift_snd, hπX]
  refine IsWeakEquivalence.of_baseChange (p := t) (fun y ↦ ?_) ?_
  · obtain ⟨x, hx⟩ := h₀ y
    refine ⟨sec.app _ x, Eq.trans (congrArg SSet.π₀.mk ?_) hx⟩
    rw [← NatTrans.comp_app_apply, show sec ≫ t = f₀ by simp [sec, t, q]]
  refine (IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso pb.isoPullback.hom)).1 ?_
  rw [pb.isoPullback_hom_snd]
  refine (IsWeakEquivalence.comp_iff_right (hX.complete.comp hk)).1 ?_
  have eσ : X.toInvertibleEdges ≫ k ≫ (componentsSubcomplex O T).ι = X.deg₀ ≫ γ :=
    congrArg (X.toInvertibleEdges ≫ ·) (componentsLift_ι _ _ _)
  have : (X.toInvertibleEdges ≫ k) ≫ b = sec := by
    refine pullback.hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [← cancel_mono Y.invertibleEdges.ι]
      simp only [sec, Category.assoc, reassoc_of% hbi, hπY, reassoc_of% eσ, γ,
        pullback.lift_fst]
      exact f.naturality (SimplexCategory.σ 0).op
    · simp only [sec, Category.assoc, reassoc_of% hbq, pullback.lift_snd_assoc,
        CartesianMonoidalCategory.lift_fst, hπX, reassoc_of% eσ, γ]
      simp only [edgeEnds, CartesianMonoidalCategory.lift_fst_assoc]
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f₀) σ_δ_zero)).trans
        (Category.id_comp _)
    · simp only [sec, Category.assoc, reassoc_of% hbq, pullback.lift_snd_assoc,
        CartesianMonoidalCategory.lift_snd, hπX, reassoc_of% eσ, γ]
      exact σ_δ_one
  rwa [this]

omit hff in
/-- A fully faithful map of complete Segal spaces which meets every component of objects is a
levelwise weak equivalence. -/
theorem isWeakEquivalence_app_of_fullyFaithful (hX : X.IsCompleteSegalSpace)
    (hY : Y.IsCompleteSegalSpace) (f : X ⟶ Y)
    (hff : ∀ x y : (X _⦋0⦌) _⦋0⦌, IsWeakEquivalence (edgesBetweenMap f x y))
    (h₀ : ∀ y : (Y _⦋0⦌) _⦋0⦌, ∃ x, SSet.π₀.mk ((f.app (op ⦋0⦌)).app _ x) = SSet.π₀.mk y)
    (a : SimplexCategoryᵒᵖ) : IsWeakEquivalence (f.app a) := by
  have := hX.isKan
  have := hY.isKan
  have : SSet.KanComplex (X _⦋0⦌ ⊗ X _⦋0⦌) := kanComplex_tensor
  have : SSet.KanComplex (Y _⦋0⦌ ⊗ Y _⦋0⦌) := kanComplex_tensor
  have := hG.fibration_edgeEnds
  have hw := isWeakEquivalence_app_zero_of_fullyFaithful hF hG hff hX hY h₀
  have w : f.app (op ⦋1⦌) ≫ edgeEnds Y =
      edgeEnds X ≫ (f.app (op ⦋0⦌) ⊗ₘ f.app (op ⦋0⦌)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [edgeEnds, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_fst_assoc,
        CartesianMonoidalCategory.lift_snd_assoc] <;>
      exact (f.naturality _).symm
  have h₁ : IsWeakEquivalence (f.app (op ⦋1⦌)) := by
    rw [← pullback.lift_fst (f.app (op ⦋1⦌)) (edgeEnds X) w]
    exact (isWeakEquivalence_toEdgesOver hF hG hff w).comp
      (IsWeakEquivalence.of_isPullback (hw.tensorHom hw) (IsPullback.of_hasPullback _ _))
  obtain ⟨a⟩ := a
  induction a using SimplexCategory.rec with | _ a =>
  exact hF.isWeakEquivalence_app_of_segal f hX.toIsSegalSpace hG hY.toIsSegalSpace hw h₁ a

end Canon.SimplicialSpace
