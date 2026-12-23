import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.InverseImageCyclic
import Canon.Lemmas.ClassicalLanglands.LocalFrame.ExtendedCoordinates
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionStalk
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.IntermediateClauses

/-!
# The inverse image of a delta module along a smooth morphism

Let `f : X → Y` be smooth and let a module on `Y` be, on a chart, the delta module of a coordinate
subspace.  Near each point over the chart its inverse image is the delta module of the preimage,
cut out by the pullbacks of the same coordinates in coordinates extending them.

## Main results

* `ClassicalLanglands.exists_deltaChart_transferPullback`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry SatakePackage.SatakeTheory TopologicalSpace

namespace SatakePackage.DifferentialFrame

open _root_.DifferentialFrame

variable {R B D E : Type u} [CommRing R] [CommRing B] [Ring D] [Ring E] {n d : ℕ}
  {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame B E (n + d)} {φ : R →+* B}
  {T : Set R} {S : Set (Fin n)} {M N : Type u} [AddCommGroup M] [Module D M] [AddCommGroup N]
  [Module E N]

/-- `nonempty_linearEquiv_of_isBaseChangeMap` for left ideals that are equal to the spans. -/
theorem nonempty_linearEquiv_of_relations
    (hcast : ∀ i r, Ψ.der (Fin.castAdd d i) (φ r) = φ (Φ.der i r))
    (hnat : ∀ j r, Ψ.der (Fin.natAdd n j) (φ r) = 0) {J : Submodule D D}
    (hJ : J = Submodule.span D (Φ.coeff '' T ∪ Φ.op '' S)) (ε : Nonempty ((D ⧸ J) ≃ₗ[D] M))
    {v : M →+ N}
    (hv : letI := Module.compHom M Φ.coeff; letI := Module.compHom N Ψ.coeff
      φ.IsBaseChangeMap v)
    (hop : ∀ i x, Ψ.op (Fin.castAdd d i) • v x = v (Φ.op i • x))
    (hkill : ∀ j x, Ψ.op (Fin.natAdd n j) • v x = 0) {J' : Submodule E E}
    (hJ' : J' = Submodule.span E (Ψ.coeff '' (φ '' T) ∪
      Ψ.op '' (Fin.castAdd d '' S ∪ Set.range (Fin.natAdd n)))) :
    Nonempty ((E ⧸ J') ≃ₗ[E] N) := by
  subst hJ hJ'
  obtain ⟨ε⟩ := ε
  exact nonempty_linearEquiv_of_isBaseChangeMap hcast hnat ε hv hop hkill

/-- A base change map whose scalars act through two rings of operators. -/
theorem isBaseChangeMap_compHom {M₀ N₀ : Type u} [AddCommGroup M₀] [Module R M₀] [AddCommGroup N₀]
    [Module B N₀] {v₀ : M₀ →+ N₀} (h : φ.IsBaseChangeMap v₀) (p : R →+* D) (q : B →+* E)
    (eM : M₀ ≃+ M) (eN : N₀ ≃+ N) (hp : ∀ r m, eM (r • m) = p r • eM m)
    (hq : ∀ b n, eN (b • n) = q b • eN n) {v : M →+ N} (hv : ∀ m, v (eM m) = eN (v₀ m)) :
    letI := Module.compHom M p; letI := Module.compHom N q
    φ.IsBaseChangeMap v := by
  let : Module R M := Module.compHom M p
  let : Module B N := Module.compHom N q
  exact h.of_addEquiv (RingEquiv.refl _) (RingEquiv.refl _) (fun _ => rfl) eM eN hp hq hv

end SatakePackage.DifferentialFrame

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

/-- The indices outside a set of first ones are the other first ones and the last ones. -/
theorem compl_image_castAdd {n d : ℕ} (S : Set (Fin n)) :
    (Fin.castAdd d '' S)ᶜ = Fin.castAdd d '' Sᶜ ∪ Set.range (Fin.natAdd n) := by
  ext i
  induction i using Fin.addCases with
  | left i => simp [Fin.ext_iff]; grind
  | right j => simp [Fin.ext_iff]; omega

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [Smooth Y.hom] [Smooth f.left] {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}

omit [CharZero k] [Smooth Y.hom] [Smooth f.left] in
theorem one_functionSMul {U : Y.left.Opens} (m : DSections M U) : functionSMul M 1 m = m :=
  (congrArg (fun P => operatorSMul M P m) (mulOn Y U).map_one).trans
    (one_smul ((differentialOperatorSheaf Y).obj.obj (Opposite.op U)) m)

omit [CharZero k] [Smooth Y.hom] [Smooth f.left] in
theorem zero_functionSMul {U : Y.left.Opens} (m : DSections M U) : functionSMul M 0 m = 0 :=
  (congrArg (fun P => operatorSMul M P m) (mulOn Y U).map_zero).trans
    (zero_smul ((differentialOperatorSheaf Y).obj.obj (Opposite.op U)) m)

omit [Smooth Y.hom] [Smooth f.left] in
/-- In extended coordinates the first derivations act through those of the target and the others
kill the sections `1 ⊗ m`. -/
theorem op_smul_transferUnitOn {V : Y.left.Opens} (hV : IsAffineOpen V) {n d : ℕ}
    (c : CoordinateSystem k Γ(Y.left, V) (Fin n)) {W : X.left.Opens} (hW : IsAffineOpen W)
    (hWV : W ≤ f.left ⁻¹ᵁ V) (e : CoordinateSystem k Γ(X.left, W) (Fin (n + d)))
    (he : ∀ i, e.coord (Fin.castAdd d i) = pullbackSections f hWV (c.coord i))
    (m : DSections M V) :
    (∀ i, operatorSMul (transferPullback f M)
        ((differentialFrameOn X hW e).op (Fin.castAdd d i)) (transferUnitOn f M hWV m) =
      transferUnitOn f M hWV (operatorSMul M ((differentialFrameOn Y hV c).op i) m)) ∧
    ∀ j, operatorSMul (transferPullback f M)
      ((differentialFrameOn X hW e).op (Fin.natAdd n j)) (transferUnitOn f M hWV m) = 0 := by
  have key := fun t => operatorSMul_transferUnitOn f hV c hWV
    (v := (differentialFrameOn X hW e).op t)
    (fun T => isVectorField_restrictOperators_op hW e (le_refl W) t T) M m
  refine ⟨fun i => (key _).trans ?_, fun j => (key _).trans (Finset.sum_eq_zero fun l _ => ?_)⟩
  · classical
    rw [Finset.sum_eq_single i]
    · rw [differentialFrameOn_op_apply, ← he, CoordinateSystem.deriv_coord, if_pos rfl,
        one_functionSMul]
    · intro l _ hl
      rw [differentialFrameOn_op_apply, ← he, CoordinateSystem.deriv_coord,
        if_neg fun h => hl (Fin.castAdd_injective n d h).symm, zero_functionSMul]
    · exact fun h => absurd (Finset.mem_univ i) h
  · rw [differentialFrameOn_op_apply, deriv_natAdd_pullbackSections f c hWV e he,
      zero_functionSMul]

omit [Smooth f.left] in
/-- The inverse image of a delta module is a delta module in extended coordinates. -/
theorem isDeltaOn_transferPullback (hM : isQuasicoherentDModule Y M) {V : Y.left.Opens}
    (hV : IsAffineOpen V) {n d : ℕ} (c : CoordinateSystem k Γ(Y.left, V) (Fin n)) (S : Set (Fin n))
    (hε : IsDeltaOn M hV c S) {W : X.left.Opens} (hW : IsAffineOpen W) (hWV : W ≤ f.left ⁻¹ᵁ V)
    (e : CoordinateSystem k Γ(X.left, W) (Fin (n + d)))
    (he : ∀ i, e.coord (Fin.castAdd d i) = pullbackSections f hWV (c.coord i)) :
    IsDeltaOn (transferPullback f M) hW e (Fin.castAdd d '' S) := by
  have : ((forgetAction Y).obj M).IsQuasicoherent := hM
  have hb := DModuleMap.isBaseChangeMap_of_bijective
    (bijective_stalkBaseChange_transferUnit f M) hV hW hWV
  let Φ : DifferentialFrame Γ(Y.left, V) (differentialOperatorsOn Y V) n :=
    differentialFrameOn Y hV c
  let Ψ : DifferentialFrame Γ(X.left, W) (differentialOperatorsOn X W) (n + d) :=
    differentialFrameOn X hW e
  let v : dSections M V →+ dSections (transferPullback f M) W := transferUnitOn f M hWV
  have hrule := op_smul_transferUnitOn f hV c hW hWV e he (M := M)
  have hrel : deltaRelations hV c S = Submodule.span _ (Φ.coeff '' (c.coord '' S) ∪ Φ.op '' Sᶜ) :=
    by rw [← Set.image_comp]; rfl
  have hrel' : deltaRelations hW e (Fin.castAdd d '' S) =
      Submodule.span _ (Ψ.coeff '' ((pullbackSections f hWV).toRingHom '' (c.coord '' S)) ∪
        Ψ.op '' (Fin.castAdd d '' Sᶜ ∪ Set.range (Fin.natAdd n))) := by
    simp only [deltaRelations, compl_image_castAdd, ← Set.image_comp]
    exact congrArg (fun s => Submodule.span _ (s ∪ _))
      (Set.image_congr fun i _ => by simp [he]; rfl)
  refine DifferentialFrame.nonempty_linearEquiv_of_relations (Φ := Φ) (Ψ := Ψ)
    (φ := (pullbackSections f hWV).toRingHom) (v := v)
    (fun i r => deriv_castAdd_pullbackSections f c hWV e he i r)
    (fun j r => deriv_natAdd_pullbackSections f c hWV e he j r)
    hrel hε (DifferentialFrame.isBaseChangeMap_compHom (M := dSections M V)
      (N := dSections (transferPullback f M) W) hb Φ.coeff Ψ.coeff (AddEquiv.refl _)
      (AddEquiv.refl _) (fun r m => ?_) (fun r m => ?_) fun m => ?_)
    (fun i m => (hrule m).1 i) (fun j m => (hrule m).2 j) hrel'
  · show _ = operatorSMul M (Φ.coeff r) m
    rw [coe_differentialFrameOn_coeff]
    rfl
  · show _ = operatorSMul (transferPullback f M) (Ψ.coeff r) m
    rw [coe_differentialFrameOn_coeff]
    rfl
  · exact (restrict_transferUnitOn f M le_rfl hWV m).symm

/-- **The inverse image of a delta module along a smooth morphism is the delta module of the
preimage.** -/
theorem exists_deltaChart_transferPullback (hM : isQuasicoherentDModule Y M) {V : Y.left.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : CoordinateSystem k Γ(Y.left, V) (Fin n)) (S : Set (Fin n))
    (hε : IsDeltaOn M hV c S) {Z : Set Y.left}
    (hZ : ∀ y ∈ V, y ∈ Z ↔ ∀ i ∈ S, y ∉ Y.left.basicOpen (c.coord i)) {x : X.left}
    (hx : f.left x ∈ V) :
    ∃ (W : X.left.Opens) (hW : IsAffineOpen W) (m : ℕ)
      (e : CoordinateSystem k Γ(X.left, W) (Fin m)) (S' : Set (Fin m)),
      x ∈ W ∧ (∀ y ∈ W, y ∈ f.left ⁻¹' Z ↔ ∀ i ∈ S', y ∉ X.left.basicOpen (e.coord i)) ∧
        IsDeltaOn (transferPullback f M) hW e S' := by
  obtain ⟨W, hW, hWV, d, e, hxW, -, he⟩ :=
    exists_extendedCoordinates f hV c (W₀ := ⊤) (x := x) trivial hx
  refine ⟨W, hW, n + d, e, Fin.castAdd d '' S, hxW, fun y hy => ?_,
    isDeltaOn_transferPullback f hM hV c S hε hW hWV e he⟩
  refine (hZ (f.left y) (hWV hy)).trans ?_
  rw [Set.forall_mem_image]
  refine forall₂_congr fun i _ => not_congr ?_
  rw [he, show X.left.basicOpen (pullbackSections f hWV (c.coord i)) =
    W ⊓ f.left ⁻¹ᵁ Y.left.basicOpen (c.coord i) from Scheme.basicOpen_appLE _ _ _ _ _]
  exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩

end SatakePackage.ClassicalLanglands

end
