import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.RatioScalar

/-!
# Determinant lines of a complex and of a subcomplex

Let the cokernel of an inclusion of two-term complexes have its cohomology in one degree, the
classes.  A basis of the classes identifies the determinant lines of the two complexes.

## Main definitions

* `MainEquivalence.RootRatio.classLine`: the map of determinant lines of a basis of the classes.

## Main results

* `MainEquivalence.RootRatio.bijective_classLine`: it is bijective.
* `MainEquivalence.RootRatio.classLine_change`: another basis multiplies it by a determinant.
* `MainEquivalence.RootRatio.classLine_tower`: the maps for two inclusions compose.
* `MainEquivalence.RootRatio.classLine_image`: it is compatible with base change.
-/

noncomputable section

universe u

open Module DetCohomology DetCohomology.Inclusion LanglandsSpectral

namespace MainEquivalence.RootRatio

variable {R : Type u} [CommRing R] {M₀ M₁ N₀ N₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁]
  [AddCommGroup N₀] [AddCommGroup N₁] [Module R M₀] [Module R M₁] [Module R N₀] [Module R N₁]
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁} {I : Inclusion d d'} {T : Type u} [AddCommGroup T]
  [Module R T] (P : Classes I T) {n : ℕ} (β : Basis (Fin n) R T)

/-- A basis of the classes extends resolutions of the subcomplex. -/
def extendRes (a : Res d) : Res d' :=
  ⟨(P.exists_framing a β).choose.approx, (P.exists_framing a β).choose.isQuis_approx a.2⟩

/-- The scalar of the twist compares the extension with any resolution. -/
theorem twistScalar_eq_extendRes (a : Res d) (b : Res d') :
    P.twistScalar a b β =
      TwoTerm.Hom.extSign a.1.cx (TwoTerm.degreeZero R n) * transition (extendRes P β a) b :=
  rfl

/-- Signs of extensions have square one. -/
theorem extSign_mul_self (C D : TwoTerm R) :
    TwoTerm.Hom.extSign C D * TwoTerm.Hom.extSign C D = 1 := by
  simp [TwoTerm.Hom.extSign, ← pow_add]

/-- The value at a resolution is the scalar of the twist times the value at the extension. -/
theorem apply_eq_twistScalar_mul (ω : detLine d') (a : Res d) (b : Res d') :
    ω.1 b = P.twistScalar a b β *
      (TwoTerm.Hom.extSign a.1.cx (TwoTerm.degreeZero R n) * ω.1 (extendRes P β a)) := by
  rw [detLine_apply ω (extendRes P β a) b, twistScalar_eq_extendRes]
  linear_combination (-(transition (extendRes P β a) b * ω.1 (extendRes P β a))) *
    extSign_mul_self a.1.cx (TwoTerm.degreeZero R n)

/-- **A basis of the classes identifies the determinant lines.** -/
def classLine : detLine d' →ₗ[R] detLine d where
  toFun ω := ⟨fun a => TwoTerm.Hom.extSign a.1.cx (TwoTerm.degreeZero R n) *
      ω.1 (extendRes P β a), fun a a' f h hf => by
    have e := apply_eq_twistScalar_mul P β ω a (extendRes P β a')
    rw [apply_eq_twistScalar_mul P β ω a' (extendRes P β a'),
      P.twistScalar_change a a' (extendRes P β a') (extendRes P β a') β β, transition_self,
      β.det_self, mul_one, mul_one, mul_comm (transition a a'), mul_assoc] at e
    rw [det_eq_transition hf]
    exact (P.isUnit_twistScalar a' (extendRes P β a') β).mul_left_cancel e⟩
  map_add' ω η := Subtype.ext (funext fun a => mul_add _ _ _)
  map_smul' r ω := Subtype.ext (funext fun a => mul_left_comm _ _ _)

/-- The values are related by the scalar of the twist. -/
theorem apply_eq_twistScalar_classLine (ω : detLine d') (a : Res d) (b : Res d') :
    ω.1 b = P.twistScalar a b β * (classLine P β ω).1 a :=
  apply_eq_twistScalar_mul P β ω a b

/-- The relation determines the map. -/
theorem classLine_apply_eq {ω : detLine d'} {a : Res d} {b : Res d'} {r : R}
    (h : ω.1 b = P.twistScalar a b β * r) : (classLine P β ω).1 a = r :=
  (P.isUnit_twistScalar a b β).mul_left_cancel
    ((apply_eq_twistScalar_classLine P β ω a b).symm.trans h)

/-- Two elements of a determinant line with one value at one resolution are equal. -/
theorem detLine_ext (a : Res d) {ω η : detLine d} (h : ω.1 a = η.1 a) : ω = η :=
  (detLineEquiv a).injective h

/-- The map is bijective. -/
theorem bijective_classLine : Function.Bijective (classLine P β) := by
  rcases isEmpty_or_nonempty (Res d') with h | ⟨⟨b⟩⟩
  · have h' : IsEmpty (Res d) := ⟨fun a => h.false (extendRes P β a)⟩
    exact ⟨fun ω η _ => Subtype.ext (funext fun b => h.elim b),
      fun η => ⟨0, Subtype.ext (funext fun a => h'.elim a)⟩⟩
  · obtain ⟨a⟩ := exists_res_of_classes P b β
    refine ⟨fun ω η h => detLine_ext b ?_, fun η => ?_⟩
    · rw [apply_eq_twistScalar_classLine P β ω a, h, ← apply_eq_twistScalar_classLine]
    · refine ⟨(detLineEquiv b).symm (P.twistScalar a b β * η.1 a), detLine_ext a ?_⟩
      exact classLine_apply_eq P β ((detLineEquiv b).apply_symm_apply _)

/-- Another basis multiplies the map by the determinant of the change. -/
theorem classLine_change (β' : Basis (Fin n) R T) (ω : detLine d') :
    classLine P β' ω = β'.det β • classLine P β ω := by
  refine Subtype.ext (funext fun a => ?_)
  refine classLine_apply_eq P β' (b := extendRes P β a) ?_
  rw [apply_eq_twistScalar_classLine P β ω a,
    P.twistScalar_change a a (extendRes P β a) (extendRes P β a) β β', transition_self,
    transition_self, one_mul, mul_one]
  show _ = _ * (β'.det β * (classLine P β ω).1 a)
  ring

/-- Corresponding bases of two modules of classes give one map. -/
theorem classLine_congr {W : Type u} [AddCommGroup W] [Module R W] (Q : Classes I W)
    (ε : T ≃ₗ[R] W) (hε : ∀ x, Q.cls x = ε (P.cls x)) (ω : detLine d') :
    classLine Q (β.map ε) ω = classLine P β ω := by
  refine Subtype.ext (funext fun a => ?_)
  refine classLine_apply_eq Q _ (b := extendRes P β a) ?_
  rw [twistScalar_congr P a (extendRes P β a) β Q ε hε]
  exact apply_eq_twistScalar_classLine P β ω a _

section Tower

variable {K₀ K₁ : Type u} [AddCommGroup K₀] [AddCommGroup K₁] [Module R K₀] [Module R K₁]
  {d'' : K₀ →ₗ[R] K₁} {J : Inclusion d'' d} {L : Inclusion d'' d'} {W : Type u} [AddCommGroup W]
  [Module R W] (Pc : Classes L W) {q : W →ₗ[R] T} (hL₀ : ∀ m, L.i₀ m = I.i₀ (J.i₀ m))
  (hL₁ : ∀ m, L.i₁ m = I.i₁ (J.i₁ m))
  (hq : ∀ (x : Submodule.comap d' (LinearMap.range L.i₁))
    (h : (x : N₀) ∈ Submodule.comap d' (LinearMap.range I.i₁)), P.cls ⟨x, h⟩ = q (Pc.cls x))
  {m : ℕ} (γ : Basis (Fin m) R (LinearMap.ker q)) (δ : Basis (Fin (m + n)) R W)
  (hδ₁ : ∀ i, δ (Fin.castAdd n i) = (γ i : W)) (hδ₂ : ∀ j, q (δ (Fin.natAdd m j)) = β j)

include hδ₁ hδ₂ in
/-- **The maps for two inclusions compose**, at a basis made of one of the kernel of the map of
classes and of lifts of one of its image. -/
theorem classLine_tower (ω : detLine d') :
    classLine Pc δ ω = classLine (kerClasses P Pc hL₀ hL₁ hq) γ (classLine P β ω) := by
  refine Subtype.ext (funext fun a'' => ?_)
  let a := extendRes (kerClasses P Pc hL₀ hL₁ hq) γ a''
  refine classLine_apply_eq Pc δ (b := extendRes P β a) ?_
  rw [twistScalar_tower P Pc hL₀ hL₁ hq γ β δ hδ₁ hδ₂ a'' a,
    apply_eq_twistScalar_classLine P β ω a,
    apply_eq_twistScalar_classLine (kerClasses P Pc hL₀ hL₁ hq) γ (classLine P β ω) a'' a]
  ring

end Tower

section Image

variable {S : Type u} [CommRing S] {φ : R →+* S} {K₀ K₁ L₀ L₁ : Type u} [AddCommGroup K₀]
  [AddCommGroup K₁] [AddCommGroup L₀] [AddCommGroup L₁] [Module S K₀] [Module S K₁] [Module S L₀]
  [Module S L₁] {e : K₀ →ₗ[S] K₁} {e' : L₀ →ₗ[S] L₁} {j₀ : M₀ →+ K₀} {j₁ : M₁ →+ K₁}
  (hj₁ : ∀ (r : R) m, j₁ (r • m) = φ r • j₁ m) (hj : ∀ m, e (j₀ m) = j₁ (d m))
  {J : Inclusion e e'} {T' : Type u} [AddCommGroup T'] [Module S T'] (Q : Classes J T')
  {q : T → T'} {k₀ : N₀ →+ L₀} {k₁ : N₁ →+ L₁} (hk₀ : φ.IsBaseChangeMap k₀)
  (hk₁ : φ.IsBaseChangeMap k₁) (hk : ∀ m, e' (k₀ m) = k₁ (d' m))
  (hi₀ : ∀ m, J.i₀ (j₀ m) = k₀ (I.i₀ m)) (hi₁ : ∀ m, J.i₁ (j₁ m) = k₁ (I.i₁ m))
  (hq : ∀ (x : Submodule.comap d' (LinearMap.range I.i₁))
    (h : k₀ (x : N₀) ∈ Submodule.comap e' (LinearMap.range J.i₁)),
    Q.cls ⟨k₀ x, h⟩ = q (P.cls x))
  (β' : Basis (Fin n) S T') (hβ : ∀ j, β' j = q (β j)) [Module.Projective R N₁]

/-- **The map is compatible with base change.** -/
theorem classLine_image {ω : detLine d'} {ω' : detLine e'}
    (h : ∀ b : Res d', ω'.1 ⟨_, Approx.isQuis_mapAlong hk₀ hk₁ hk b.2⟩ = φ (ω.1 b)) (a : Res d) :
    (classLine Q β' ω').1
        ⟨_, isQuis_imageApprox hj₁ hj P Q hk₀ hk₁ hk hi₀ hi₁ hq β β' hβ a⟩ =
      φ ((classLine P β ω).1 a) := by
  refine classLine_apply_eq Q β' ((h (extendRes P β a)).trans ?_)
  rw [twistScalar_imageApprox hj₁ hj P Q hk₀ hk₁ hk hi₀ hi₁ hq β β' hβ a _ (extendRes P β a),
    ← map_mul]
  exact congrArg φ (apply_eq_twistScalar_classLine P β ω a _)

end Image

end MainEquivalence.RootRatio

end
