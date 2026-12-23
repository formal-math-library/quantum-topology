/-
The scheme glued from the charts of `Y_n` has the chains as its points.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Cover
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.StackPoints
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.StableCover.Coaction
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# The scheme glued from the charts of `Y_n`

The diagram of graded rings of the stack charts of `Y_n` glues to a scheme over the complex
numbers whose points are the chains: it is the variety `Y_n`.  On the intersection of a set of
charts the points classify the universal chain, and the gradings give the torus action on chains
with the weights of the diagram.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.chartPointsModel`: the chain of a point.
* `FurtherTheory.EquivariantSheaf.chartPointsModel_pointsEquiv`: the chain of a point in a chart.
* `FurtherTheory.EquivariantSheaf.toModel`: the isomorphism to any scheme with the chains as points.
* `FurtherTheory.EquivariantSheaf.isTorusAction_smulHom`: the torus acts with the given weights.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

namespace FurtherTheory.EquivariantSheaf

open CautisKamnitzer

variable {N n : ℕ} (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- A point of a smaller intersection, as a point of the larger one. -/
theorem specMap_comp_chartRes_memberHom {A : Type} [CommRing A] [Algebra ℂ A] {U V : ChartSet n}
    (h : U ≤ V) (χ : chartOverlap hn V →ₐ[ℂ] A) :
    Spec.map (CommRingCat.ofHom (χ.comp (chartRes hn h)).toRingHom) ≫
        memberHom (chartDiagram hn d w) U =
      Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ memberHom (chartDiagram hn d w) V :=
  (congrArg (· ≫ memberHom (chartDiagram hn d w) U) (specMap_comp_algHom (chartRes hn h) χ)).trans
    ((Category.assoc _ _ _).trans (congrArg (Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ ·)
      (specMap_memberHom (chartDiagram hn d w) h)))

/-- Points of two members of the cover with the same chain agree. -/
theorem specMap_memberHom_eq {A : Type} [CommRing A] [Algebra ℂ A] {U V : ChartSet n}
    {φ : chartOverlap hn U →ₐ[ℂ] A} {ψ : chartOverlap hn V →ₐ[ℂ] A}
    (h : (chartChain hn U).map φ.toRingHom = (chartChain hn V).map ψ.toRingHom) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ memberHom (chartDiagram hn d w) U =
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ memberHom (chartDiagram hn d w) V := by
  let W : ChartSet n := ⟨U.1 ∪ V.1, U.2.mono Finset.subset_union_left⟩
  have hU : U ≤ W := Finset.subset_union_left
  have hV : V ≤ W := Finset.subset_union_right
  obtain ⟨χ, hχ, -⟩ := (isUniversalFor_chartChain hn W).2 A ((chartChain hn U).map φ.toRingHom)
    fun s hs => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hs
      rcases Finset.mem_union.1 hv with hv | hv
      · exact ((isUniversalFor_chartChain hn U).1 _ (Finset.mem_image_of_mem _ hv)).map _
      · rw [h]
        exact ((isUniversalFor_chartChain hn V).1 _ (Finset.mem_image_of_mem _ hv)).map _
  have h1 : φ = χ.comp (chartRes hn hU) := (isUniversalFor_chartChain hn U).algHom_ext
    ((map_comp_chartRes hn hU χ).trans hχ).symm
  have h2 : ψ = χ.comp (chartRes hn hV) := (isUniversalFor_chartChain hn V).algHom_ext
    ((map_comp_chartRes hn hV χ).trans (hχ.trans h)).symm
  rw [h1, h2, specMap_comp_chartRes_memberHom, specMap_comp_chartRes_memberHom]

variable {Y : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)} (P : PointsModel N n p)

/-- The point of the universal chain on an intersection of charts. -/
def chartPoint (U : ChartSet n) : Spec (.of (chartOverlap hn U)) ⟶ Y :=
  ((P.pointsEquiv _).symm (chartChain hn U)).1

/-- The point of a chain in the charts. -/
theorem specMap_chartPoint {A : Type} [CommRing A] [Algebra ℂ A] {U : ChartSet n}
    (φ : chartOverlap hn U →ₐ[ℂ] A) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ chartPoint hn P U =
      ((P.pointsEquiv A).symm ((chartChain hn U).map φ.toRingHom)).1 :=
  (pointsEquiv_symm_map P φ (chartChain hn U)).symm

theorem specMap_chartRes_chartPoint {U V : ChartSet n} (h : U ≤ V) :
    Spec.map (CommRingCat.ofHom (chartRes hn h).toRingHom) ≫ chartPoint hn P U =
      chartPoint hn P V := by
  rw [specMap_chartPoint, map_chartRes]
  rfl

/-- The morphism from the glued scheme to a scheme with the chains as points. -/
def toModel : coverScheme (chartDiagram hn d w) ⟶ Y :=
  colimit.desc (specDiagram (chartDiagram hn d w))
    { pt := Y
      ι :=
        { app := fun U => chartPoint hn P U.unop
          naturality := fun _ _ f => (specMap_chartRes_chartPoint hn P (leOfHom f.unop)).trans
            (Category.comp_id _).symm } }

theorem memberHom_toModel (U : ChartSet n) :
    memberHom (chartDiagram hn d w) U ≫ toModel hn d w P = chartPoint hn P U :=
  colimit.ι_desc _ _

theorem toModel_comp : toModel hn d w P ≫ p = toSpecComplex (chartDiagram hn d w) :=
  hom_ext_member fun U => by
    rw [← Category.assoc, memberHom_toModel, memberHom_toSpecComplex]
    exact ((P.pointsEquiv _).symm (chartChain hn U)).2

/-- The chart of a word is a stack chart. -/
theorem isOpenImmersion_chartPoint_chart (v : Fin n → Fin 2) :
    IsOpenImmersion (chartPoint hn P (chart v)) := by
  let u : ℕ → Fin 2 := fun k => if h : k < n then v ⟨k, h⟩ else 0
  obtain ⟨L, hL⟩ := Chain.exists_universal_stackFrame u hn
  have h1 := isOpenImmersion_stackPoint P (show IsStackUniversal u hn L from hL)
  have h2 : chartFrames (N := N) hn (chart v) = {stackFrame u hn} := Finset.image_singleton _ _
  obtain ⟨φ, hφ, -⟩ := hL.2 _ (chartChain hn (chart v))
    ((isUniversalFor_chartChain hn (chart v)).1 _ (by rw [h2]; exact Finset.mem_singleton_self _))
  obtain ⟨ψ, hψ, -⟩ := (isUniversalFor_chartChain hn (chart v)).2 _ L fun s hs => by
    rw [h2] at hs
    exact Finset.mem_singleton.1 hs ▸ hL.1
  have h3 : ψ.comp φ = AlgHom.id ℂ _ := by
    obtain ⟨χ, -, hχ⟩ := hL.2 _ L hL.1
    rw [hχ (ψ.comp φ) ((L.map_map φ.toRingHom ψ.toRingHom).symm.trans (by rw [hφ, hψ])),
      hχ (AlgHom.id ℂ _) L.map_id]
  have h4 : φ.comp ψ = AlgHom.id ℂ _ := (isUniversalFor_chartChain hn (chart v)).algHom_ext
    ((((chartChain hn (chart v)).map_map ψ.toRingHom φ.toRingHom).symm.trans
      (by rw [hψ, hφ])).trans (chartChain hn (chart v)).map_id.symm)
  have h5 : IsIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
    refine ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom), ?_, ?_⟩ <;>
      rw [← specMap_comp_algHom] <;> [rw [h4]; rw [h3]] <;> exact Spec.map_id _
  have h6 : chartPoint hn P (chart v) =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ((P.pointsEquiv _).symm L).1 := by
    rw [← pointsEquiv_symm_map, hφ]
    rfl
  rw [h6]
  infer_instance

instance (U : ChartSet n) : IsOpenImmersion (chartPoint hn P U) := by
  obtain ⟨v, hv⟩ := U.2
  have h : chart v ≤ U := Finset.singleton_subset_iff.2 hv
  have h1 := isOpenImmersion_chartPoint_chart hn P v
  have h2 : IsOpenImmersion (Spec.map (CommRingCat.ofHom (chartRes (N := N) hn h).toRingHom)) :=
    inferInstanceAs (IsOpenImmersion ((specDiagram (chartDiagram hn 0 0)).map (homOfLE h).op))
  rw [← specMap_chartRes_chartPoint hn P h]
  infer_instance

/-- Affine points in two members with the same image in the model agree. -/
theorem eq_of_comp_toModel_eq {R : CommRingCat.{0}}
    {a b : Spec R ⟶ coverScheme (chartDiagram hn d w)} {U V : ChartSet n}
    {a' : Spec R ⟶ Spec (.of (chartOverlap hn U))}
    {b' : Spec R ⟶ Spec (.of (chartOverlap hn V))}
    (ha : a' ≫ memberHom (chartDiagram hn d w) U = a)
    (hb : b' ≫ memberHom (chartDiagram hn d w) V = b)
    (h : a ≫ toModel hn d w P = b ≫ toModel hn d w P) : a = b := by
  subst ha hb
  obtain ⟨f, rfl⟩ := Spec.map_surjective a'
  obtain ⟨g, rfl⟩ := Spec.map_surjective b'
  have h1 : Spec.map f ≫ chartPoint hn P U = Spec.map g ≫ chartPoint hn P V :=
    (congrArg (Spec.map f ≫ ·) (memberHom_toModel hn d w P U).symm).trans
      ((Category.assoc _ _ _).symm.trans (h.trans ((Category.assoc _ _ _).trans
        (congrArg (Spec.map g ≫ ·) (memberHom_toModel hn d w P V)))))
  let := (f.hom.comp (algebraMap ℂ (chartOverlap hn U))).toAlgebra
  have h2 : CommRingCat.ofHom (algebraMap ℂ (chartOverlap hn V)) ≫ g =
      CommRingCat.ofHom (algebraMap ℂ (chartOverlap hn U)) ≫ f := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_comp]
    exact (congrArg (Spec.map g ≫ ·) ((P.pointsEquiv _).symm (chartChain hn V)).2.symm).trans
      (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) h1.symm).trans
        (Category.assoc _ _ _))).trans
          (congrArg (Spec.map f ≫ ·) ((P.pointsEquiv _).symm (chartChain hn U)).2)))
  let φ : chartOverlap hn U →ₐ[ℂ] R := { f.hom with commutes' := fun _ => rfl }
  let ψ : chartOverlap hn V →ₐ[ℂ] R :=
    { g.hom with commutes' := fun r => congrArg (fun k => k.hom r) h2 }
  refine specMap_memberHom_eq hn d w (φ := φ) (ψ := ψ) ((P.pointsEquiv R).symm.injective
    (Subtype.ext ?_))
  rw [← specMap_chartPoint, ← specMap_chartPoint]
  exact h1

instance : Mono (toModel hn d w P) where
  right_cancellation {T} a b hab := Scheme.hom_ext_of_forall _ _ fun t => by
    obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.1
      ((iSup_member (chartDiagram hn d w)).ge (show a t ∈ _ from trivial))
    obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.1
      ((iSup_member (chartDiagram hn d w)).ge (show b t ∈ _ from trivial))
    obtain ⟨R, f, hf, ht, hle⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (show t ∈ a ⁻¹ᵁ member _ U ⊓ b ⁻¹ᵁ member _ V from ⟨hU, hV⟩)
    refine ⟨f.opensRange, ht, ?_⟩
    rw [← f.isoOpensRange_inv_comp, Category.assoc, Category.assoc]
    refine congrArg (f.isoOpensRange.inv ≫ ·) (eq_of_comp_toModel_eq hn d w P
      (IsOpenImmersion.lift_fac (memberHom _ U) (f ≫ a) ?_)
      (IsOpenImmersion.lift_fac (memberHom _ V) (f ≫ b) ?_)
      (by rw [Category.assoc, hab, Category.assoc]))
    · rintro _ ⟨x, rfl⟩
      exact (hle ⟨x, rfl⟩).1
    · rintro _ ⟨x, rfl⟩
      exact (hle ⟨x, rfl⟩).2

/-- A chain framed by the stacks of a word is a base change of the universal chain of its
chart. -/
theorem exists_map_chartChain_eq {A : Type} [CommRing A] [Algebra ℂ A] {L : Chain A N n}
    {u : ℕ → Fin 2} (hu : L.IsFramedBy (stackFrame u hn)) :
    ∃ φ : chartOverlap hn (chart fun k : Fin n => u k) →ₐ[ℂ] A,
      (chartChain hn (chart fun k : Fin n => u k)).map φ.toRingHom = L :=
  ((isUniversalFor_chartChain hn (chart fun k => u k)).2 A L fun s hs => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hs
    rw [Finset.mem_singleton.1 hv, wordFrame_restrict]
    exact hu).exists

instance : Surjective (toModel hn d w P) where
  surj y := by
    let := (Spec.preimage (Y.fromSpecResidueField y ≫ p)).hom.toAlgebra
    have h : Y.fromSpecResidueField y ≫ p =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (Y.residueField y))) := by
      change _ = Spec.map (CommRingCat.ofHom (Spec.preimage (Y.fromSpecResidueField y ≫ p)).hom)
      rw [CommRingCat.ofHom_hom, Spec.map_preimage]
    let g : complexAlgebraPoints p (Y.residueField y) := ⟨Y.fromSpecResidueField y, h⟩
    obtain ⟨u, hu⟩ := Chain.exists_word_of_isLocalRing hn (P.pointsEquiv _ g)
    obtain ⟨φ, hφ⟩ := exists_map_chartChain_eq hn hu
    let v : Fin n → Fin 2 := fun k => u k
    have h1 : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ chartPoint hn P (chart v) =
        Y.fromSpecResidueField y := by
      rw [specMap_chartPoint, hφ, Equiv.symm_apply_apply]
    obtain ⟨x, hx⟩ : y ∈ Set.range (Y.fromSpecResidueField y) := by
      rw [Scheme.range_fromSpecResidueField]
      exact Set.mem_singleton y
    exact ⟨memberHom _ (chart v) (Spec.map (CommRingCat.ofHom φ.toRingHom) x),
      (congrArg (fun k : Spec (.of (chartOverlap hn (chart v))) ⟶ Y =>
        k (Spec.map (CommRingCat.ofHom φ.toRingHom) x))
          (memberHom_toModel hn d w P (chart v))).trans
            ((congrArg (fun k : Spec (Y.residueField y) ⟶ Y => k x) h1).trans hx)⟩

instance : Flat (toModel hn d w P) :=
  have : IsZariskiLocalAtSource @Flat.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{0})
  (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat.{0})
    (Scheme.IsLocallyDirected.openCover (specDiagram (chartDiagram hn d w)))).2 fun U => by
      have h : Flat (chartPoint hn P U.unop) := inferInstance
      exact memberHom_toModel hn d w P U.unop ▸ h

instance : LocallyOfFinitePresentation (toModel hn d w P) :=
  have : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFinitePresentation.{0})
  (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFinitePresentation.{0})
    (Scheme.IsLocallyDirected.openCover (specDiagram (chartDiagram hn d w)))).2 fun U => by
      have h : LocallyOfFinitePresentation (chartPoint hn P U.unop) := inferInstance
      exact memberHom_toModel hn d w P U.unop ▸ h

/-- **The glued scheme is any scheme with the chains as points.** -/
instance : IsIso (toModel hn d w P) :=
  (isIso_iff_isOpenImmersion_and_surjective _).2
    ⟨IsOpenImmersion.of_flat_of_mono _, inferInstance⟩

/-- The points of the glued scheme are those of the model. -/
def pointsEquivModel (A : Type) [CommRing A] [Algebra ℂ A] :
    complexAlgebraPoints (toSpecComplex (chartDiagram hn d w)) A ≃ complexAlgebraPoints p A where
  toFun g := ⟨g.1 ≫ toModel hn d w P, by rw [Category.assoc, toModel_comp, g.2]⟩
  invFun g := ⟨g.1 ≫ inv (toModel hn d w P), by
    rw [Category.assoc, ← toModel_comp hn d w P, IsIso.inv_hom_id_assoc, g.2]⟩
  left_inv g := Subtype.ext (by
    change (g.1 ≫ _) ≫ _ = g.1
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  right_inv g := Subtype.ext (by
    change (g.1 ≫ _) ≫ _ = g.1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])

/-- The glued scheme has the chains as its points. -/
theorem exists_pointsModel_chartDiagram :
    ∃ e : PointsModel N n (toSpecComplex (chartDiagram hn d w)),
      ∀ (A : Type) [CommRing A] [Algebra ℂ A] (U : ChartSet n) (φ : chartOverlap hn U →ₐ[ℂ] A)
        (g : complexAlgebraPoints (toSpecComplex (chartDiagram hn d w)) A),
          g.1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ memberHom (chartDiagram hn d w) U →
            e.pointsEquiv A g = (chartChain hn U).map φ.toRingHom := by
  obtain ⟨m, fr, hfr⟩ := exists_surjective_frames (N := N) (n := n) (by omega)
  obtain ⟨P⟩ := nonempty_pointsModel_chainScheme hfr
  refine ⟨{
    pointsEquiv := fun A _ _ => (pointsEquivModel hn d w P A).trans (P.pointsEquiv A)
    natural := fun A B _ _ _ _ f g g' h => P.natural A B f _ _
      ((congrArg (· ≫ toModel hn d w P) h).trans (Category.assoc _ _ _)) },
    fun A _ _ U φ g h => ?_⟩
  refine (Equiv.eq_symm_apply (P.pointsEquiv A)
    (y := pointsEquivModel hn d w P A g)).1 (Subtype.ext ?_)
  rw [← specMap_chartPoint]
  exact (congrArg (· ≫ toModel hn d w P) h).trans ((Category.assoc _ _ _).trans
    (congrArg (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ·) (memberHom_toModel hn d w P U)))

/-- **The chain of a point of the scheme glued from the charts of `Y_n`.** -/
def chartPointsModel : PointsModel N n (toSpecComplex (chartDiagram hn d w)) :=
  (exists_pointsModel_chartDiagram hn d w).choose

variable {hn d w} in
/-- A point of an intersection of charts has the chain that it classifies. -/
theorem chartPointsModel_pointsEquiv {A : Type} [CommRing A] [Algebra ℂ A] {U : ChartSet n}
    {φ : chartOverlap hn U →ₐ[ℂ] A}
    {g : complexAlgebraPoints (toSpecComplex (chartDiagram hn d w)) A}
    (h : g.1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ memberHom (chartDiagram hn d w) U) :
    (chartPointsModel hn d w).pointsEquiv A g = (chartChain hn U).map φ.toRingHom :=
  (exists_pointsModel_chartDiagram hn d w).choose_spec A U φ g h

open LaurentPolynomial LaurentCoaction

/-- The action on the functions on an intersection of charts moves the universal chain. -/
theorem map_chartChain_productMap {A : Type} [CommRing A] [Algebra ℂ A] {U : ChartSet n}
    (x : chartOverlap hn U →ₐ[ℂ] A) (τ : ℂ[T;T⁻¹] →ₐ[ℂ] A) {t : Aˣ} (ht : τ (T 1) = t) :
    (chartChain hn U).map ((Algebra.TensorProduct.productMap τ x).comp
        (actHom (chartDiagram hn d w) U)).toRingHom =
      ((chartChain hn U).map x.toRingHom).torusSMul d w t := by
  let θ : (chartOverlap hn U)[T;T⁻¹] →ₐ[ℂ] A :=
    (Algebra.TensorProduct.productMap τ x).comp (laurentTensor (chartOverlap hn U))
  have hC (a : chartOverlap hn U) : θ (C a) = x a := by
    have h : laurentTensor (chartOverlap hn U) (C a) = 1 ⊗ₜ a := by
      rw [← mul_one (C a), ← T_zero, laurentTensor_C_mul_T, neg_zero, T_zero]
    show Algebra.TensorProduct.productMap τ x (laurentTensor _ (C a)) = _
    rw [h, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
  have hT : Units.map (θ : (chartOverlap hn U)[T;T⁻¹] →* A) (unitT (chartOverlap hn U)) = t⁻¹ := by
    have h : laurentTensor (chartOverlap hn U) (T 1) = T (-1) ⊗ₜ 1 := by
      rw [← one_mul (T 1), ← map_one C, laurentTensor_C_mul_T]
    refine Units.ext (left_inv_eq_right_inv (a := (t : A)) ?_ t.mul_inv)
    show Algebra.TensorProduct.productMap τ x (laurentTensor _ (T 1)) * t = 1
    rw [h, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, ← ht, ← map_mul, ← T_add,
      neg_add_cancel, T_zero, map_one]
  have h1 : (chartChain hn U).map (θ.comp (chartCoaction hn d w U)).toRingHom =
      (((chartChain hn U).map C).scale ((isWeight_neg_torusWeight d w).isShiftCompatible
        (unitT (chartOverlap hn U)))).map θ.toRingHom :=
    ((chartChain hn U).map_map (chartCoaction hn d w U).toRingHom θ.toRingHom).symm.trans
      (congrArg (Chain.map θ.toRingHom) (chartCoaction_spec hn d w U).1)
  have h2 : ((chartChain hn U).map C).map θ.toRingHom = (chartChain hn U).map x.toRingHom :=
    ((chartChain hn U).map_map C θ.toRingHom).trans
      (congrArg (fun f => Chain.map f (chartChain hn U)) (RingHom.ext hC))
  refine Eq.trans h1 (Chain.ext (funext fun i => ?_))
  refine (coordMap_map_scaleEquiv θ.toRingHom _ (((chartChain hn U).map C).space i)).trans ?_
  have h3 : Submodule.coordMap θ.toRingHom (((chartChain hn U).map C).space i) =
      ((chartChain hn U).map x.toRingHom).space i := congrArg (fun L : Chain A N n => L.space i) h2
  have h4 (q : Fin 2 × Fin N) : Units.map (θ.toRingHom : (chartOverlap hn U)[T;T⁻¹] →* A)
      (unitT (chartOverlap hn U) ^ (-torusWeight d w q)) = t ^ torusWeight d w q := by
    rw [map_zpow]
    refine (congrArg (· ^ (-torusWeight d w q)) hT).trans ?_
    rw [inv_zpow', neg_neg]
  rw [h3, funext h4]
  rfl

open MonoidalCategory CartesianMonoidalCategory

/-- The action on the points of an intersection of charts. -/
theorem comp_smulHom_eq {A : Type} [CommRing A] [Algebra ℂ A] {U : ChartSet n}
    {s : Spec (.of A) ⟶ (multiplicativeGroup ⊗ overScheme (chartDiagram hn d w)).left}
    {τ : ℂ[T;T⁻¹] →ₐ[ℂ] A} {x : chartOverlap hn U →ₐ[ℂ] A}
    (h1 : s ≫ (fst multiplicativeGroup (overScheme (chartDiagram hn d w))).left =
      Spec.map (CommRingCat.ofHom τ.toRingHom))
    (h2 : s ≫ (snd multiplicativeGroup (overScheme (chartDiagram hn d w))).left =
      Spec.map (CommRingCat.ofHom x.toRingHom) ≫ memberHom (chartDiagram hn d w) U) :
    s ≫ (smulHom (chartDiagram hn d w)).left =
      Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.productMap τ x).comp
        (actHom (chartDiagram hn d w) U)).toRingHom) ≫ memberHom (chartDiagram hn d w) U := by
  have h0 : s ≫ (multiplicativeGroup ⊗ overScheme (chartDiagram hn d w)).hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
    rw [← Over.w (fst multiplicativeGroup (overScheme (chartDiagram hn d w))), ← Category.assoc, h1]
    exact (Spec.map_comp _ _).symm.trans (congrArg (fun f => Spec.map (CommRingCat.ofHom f))
      τ.comp_algebraMap)
  let S : (Spec (.of A)).asOver (Spec (.of ℂ)) ⟶
    multiplicativeGroup ⊗ overScheme (chartDiagram hn d w) := Over.homMk s h0
  have hS : S = lift (specOver τ) (specOver x ≫ memberOver (chartDiagram hn d w) U) :=
    CartesianMonoidalCategory.hom_ext _ _
      ((Over.OverMorphism.ext h1).trans (lift_fst _ _).symm)
      ((Over.OverMorphism.ext h2).trans (lift_snd _ _).symm)
  exact congrArg (fun f => f.left) ((congrArg (· ≫ smulHom (chartDiagram hn d w)) hS).trans
    (lift_specOver_smulHom (X := chartDiagram hn d w) τ (U := U) x))

/-- The torus action on chains commutes with base change. -/
theorem map_torusSMul {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t : Aˣ)
    (L : Chain A N n) : (L.torusSMul d w t).map f = (L.map f).torusSMul d w (Units.map f t) := by
  have h (q : Fin 2 × Fin N) : Units.map (f : A →* B) (t ^ torusWeight d w q) =
      Units.map (f : A →* B) t ^ torusWeight d w q := map_zpow _ _ _
  refine Chain.ext (funext fun i => (coordMap_map_scaleEquiv f _ (L.space i)).trans ?_)
  rw [funext h]
  rfl

/-- **The torus moves the chains of the glued scheme by the given weights.** -/
theorem isTorusAction_smulHom : IsTorusAction (chartPointsModel hn d w) d w
    (smulHom (chartDiagram hn d w)).left := by
  refine ⟨(Over.w (smulHom (chartDiagram hn d w))).trans pullback.condition,
    fun A _ _ t s y y' h1 h2 h3 => ?_⟩
  let e := chartPointsModel hn d w
  obtain ⟨σ, _, h, hh, hu⟩ := exists_finite_cover
    ((e.pointsEquiv A y).exists_isFramedBy_stackFrame hn)
  refine Chain.eq_of_forall_map_eq h (fun j => Localization.Away (h j)) hh fun j => ?_
  let B := Localization.Away (h j)
  let f : A →ₐ[ℂ] B := IsScalarTower.toAlgHom ℂ A B
  obtain ⟨u, hu⟩ := hu j
  obtain ⟨φ, hφ⟩ := exists_map_chartChain_eq hn hu
  have hpt (g : complexAlgebraPoints (toSpecComplex (chartDiagram hn d w)) A) :
      (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ g.1) ≫ toSpecComplex (chartDiagram hn d w) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) := by
    rw [Category.assoc, g.2, ← Spec.map_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) f.comp_algebraMap
  have hy : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ y.1 =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ memberHom (chartDiagram hn d w) _ := by
    have h4 : (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ memberHom (chartDiagram hn d w)
        (chart fun k : Fin n => u k)) ≫ toSpecComplex (chartDiagram hn d w) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) := by
      refine (Category.assoc _ _ _).trans ((congrArg (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ·)
        (memberHom_toSpecComplex _ _)).trans ((Spec.map_comp _ _).symm.trans ?_))
      exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) φ.comp_algebraMap
    refine congrArg Subtype.val ((e.pointsEquiv B).injective (a₁ := ⟨_, hpt y⟩) (a₂ := ⟨_, h4⟩) ?_)
    exact (pointsEquiv_eq_map e f y ⟨_, hpt y⟩ rfl).trans
      (hφ.symm.trans (chartPointsModel_pointsEquiv (g := ⟨_, h4⟩) rfl).symm)
  have h4 := comp_smulHom_eq hn d w (s := Spec.map (CommRingCat.ofHom f.toRingHom) ≫ s)
    (τ := f.comp (unitPoint t)) (x := φ)
    ((Category.assoc _ _ _).trans ((congrArg (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ·)
      h1).trans (specMap_comp_algHom (unitPoint t) f).symm))
    ((Category.assoc _ _ _).trans
      ((congrArg (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ·) h2).trans hy))
  have h5 := pointsEquiv_eq_map e f y' ⟨_, hpt y'⟩ rfl
  have h6 := chartPointsModel_pointsEquiv (hn := hn) (d := d) (w := w) (g := ⟨_, hpt y'⟩)
    ((congrArg (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ·) h3.symm).trans
      ((Category.assoc _ _ _).symm.trans h4))
  have h7 : f.comp (unitPoint t) (T 1) = Units.map (algebraMap A B : A →* B) t :=
    congrArg f ((eval₂_T _ _ 1).trans (by rw [zpow_one]))
  rw [map_torusSMul, ← hφ, ← map_chartChain_productMap hn d w φ _ h7]
  exact h5.symm.trans h6

end FurtherTheory.EquivariantSheaf

end
