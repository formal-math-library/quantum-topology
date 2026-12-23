import Canon.Lemmas.MatrixFactorization.EquivariantWeights
import Canon.Lemmas.MatrixFactorization.IntertwinerProjection
import Canon.Lemmas.OblomkovRozansky.HyperDifferential

/-!
# Functoriality of the hypercohomology and the homogeneous projections

A map of periodic complexes acts on the cochains of the chart cover, commuting with the total
differential, so hypercohomology is functorial (`hypercohomologyMap`).  As the localised actions
are rational, cochains are sums of weight vectors for the torus and the parity; the projections on
the homogeneous ones commute with the differential and with the maps
(`hyperDifferential_homogeneousProjection`, `cochainMap_homogeneousProjection`).
-/

noncomputable section

open MatrixFactorization CategoryTheory

namespace OblomkovRozansky.PeriodicComplex

open FreeTriple

variable {n : ℕ} {P Q R : PeriodicComplex n}

/-- The map on cochains of a map of complexes. -/
def cochainMap (f : P ⟶ Q) : P.Cochain →ₗ[ℂ] Q.Cochain :=
  LinearMap.pi fun J => LinearMap.pi fun T =>
    (localHom J f.linear).restrictScalars ℂ ∘ₗ LinearMap.proj T ∘ₗ LinearMap.proj J

/-- A component of the map on cochains. -/
theorem cochainMap_apply (f : P ⟶ Q) (x : P.Cochain) (J : Finset (ChartIndex n))
    (T : Finset (Root n 1)) : cochainMap f x J T = localHom J f.linear (x J T) := by
  simp [cochainMap]

/-- The map of cochains commutes with the localised actions. -/
theorem localHom_linear_localRep (f : P ⟶ Q) (J : Finset (ChartIndex n))
    (h : EquivGroup Unit n 1) (y : P.Local J) :
    localHom J f.linear (P.localRep J h y) = Q.localRep J h (localHom J f.linear y) :=
  (localHom_localRep f.linear (c := 1) (fun m => by rw [one_smul, f.map_rep]) y).trans
    (one_smul _ _)

/-- Localised maps compose. -/
theorem localHom_comp (J : Finset (ChartIndex n)) (f : P.carrier →ₗ[functions n] Q.carrier)
    (g : Q.carrier →ₗ[functions n] R.carrier) (y : P.Local J) :
    localHom J (g ∘ₗ f) y = localHom J g (localHom J f y) :=
  LinearMap.congr_fun (IsLocalizedModule.map_comp' (Submonoid.powers (coverFunction J))
    (P.toLocal J) (Q.toLocal J) (R.toLocal J) f g) y

/-- A map of complexes commutes with the localised differentials. -/
theorem localHom_linear_differential (f : P ⟶ Q) (J : Finset (ChartIndex n)) (y : P.Local J) :
    localHom J f.linear (P.localMap J P.differential y) =
      Q.localMap J Q.differential (localHom J f.linear y) := by
  refine (localHom_comp J _ _ y).symm.trans ?_
  rw [show f.linear ∘ₗ P.differential = Q.differential ∘ₗ f.linear from
    LinearMap.ext f.map_differential]
  exact localHom_comp J _ _ y

/-- **The map on cochains commutes with the total differentials.** -/
theorem cochainMap_hyperDifferential (f : P ⟶ Q) (x : P.Cochain) :
    cochainMap f (P.hyperDifferential x) = Q.hyperDifferential (cochainMap f x) := by
  funext J T
  rw [cochainMap_apply, hyperDifferential_apply, hyperDifferential_apply, map_add, map_add,
    LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, map_sum, cochainMap_apply,
    localHom_linear_differential]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi => ?_)) ?_
  · rw [LinearMap.map_smul_of_tower, cochainMap_apply]
    exact congrArg _ (localHom_restriction (J.erase_subset i) f.linear _)
  · refine congrArg _ ?_
    refine (ceMap_map (P.isRationalRep_localRep J) (Q.isRationalRep_localRep J)
      ((localHom J f.linear).restrictScalars ℂ)
      (fun a t y => localHom_linear_localRep f J _ y) (x J) T).symm.trans ?_
    exact congrArg (fun z => ceMap (Q.isRationalRep_localRep J) z T)
      (funext fun U => (cochainMap_apply f x J U).symm)

/-- The map on cochains commutes with the torus. -/
theorem cochainMap_cochainTorus (f : P ⟶ Q) (s : StrongGroup Unit n 1) (x : P.Cochain) :
    cochainMap f (P.cochainTorus s x) = Q.cochainTorus s (cochainMap f x) := by
  funext J T
  rw [cochainMap_apply, cochainTorus_apply, cochainTorus_apply, LinearMap.map_smul_of_tower,
    LinearMap.map_smul_of_tower, localHom_linear_localRep, cochainMap_apply]

/-- The map on cochains commutes with the parity. -/
theorem cochainMap_cochainParity (f : P ⟶ Q) (x : P.Cochain) :
    cochainMap f (P.cochainParity x) = Q.cochainParity (cochainMap f x) := by
  funext J T
  rw [cochainMap_apply, cochainParity_apply, cochainParity_apply, LinearMap.map_smul_of_tower,
    cochainMap_apply]
  refine congrArg _ ((localHom_comp J _ _ _).symm.trans ?_)
  rw [show f.linear ∘ₗ P.sign = Q.sign ∘ₗ f.linear from LinearMap.ext f.map_sign]
  exact localHom_comp J _ _ _

/-- The map on cochains commutes with the restriction to the cover. -/
theorem cochainMap_coverProjection (f : P ⟶ Q) (x : P.Cochain) :
    cochainMap f (P.coverProjection x) = Q.coverProjection (cochainMap f x) := by
  funext J T
  by_cases hJ : J = ∅ <;> simp [cochainMap_apply, coverProjection, hJ]

/-- The map on cochains preserves the degrees. -/
theorem cochainMap_mem_gradedCochains (f : P ⟶ Q) {q t : ℤ} {ε : ZMod 2} {x : P.Cochain}
    (hx : x ∈ P.gradedCochains q t ε) : cochainMap f x ∈ Q.gradedCochains q t ε := by
  obtain ⟨h0, h1, h2⟩ := mem_gradedCochains_iff.1 hx
  exact mem_gradedCochains_iff.2 ⟨by rw [← cochainMap_coverProjection, h0],
    by rw [← cochainMap_cochainParity, h1, map_smul],
    fun s => by rw [← cochainMap_cochainTorus, h2 s, map_smul]⟩

/-- The map on hypercohomology of a map of complexes. -/
def hypercohomologyMap (f : P ⟶ Q) (q t : ℤ) (ε : ZMod 2) :
    P.Hypercohomology q t ε →ₗ[ℂ] Q.Hypercohomology q t ε :=
  Submodule.mapQ _ _
    ((cochainMap f).restrict (fun x hx => ⟨cochainMap_mem_gradedCochains f hx.1, by
      show (Q.coverProjection * Q.hyperDifferential) (cochainMap f x) = 0
      rw [Module.End.mul_apply, ← cochainMap_hyperDifferential, ← cochainMap_coverProjection,
        show P.coverProjection (P.hyperDifferential x) = 0 from hx.2, map_zero]⟩))
    fun x hx => by
      obtain ⟨y, hy, hyx⟩ := hx
      refine ⟨cochainMap f y, cochainMap_mem_gradedCochains f hy, ?_⟩
      show (Q.coverProjection * Q.hyperDifferential) (cochainMap f y) = cochainMap f x
      rw [Module.End.mul_apply, ← cochainMap_hyperDifferential, ← cochainMap_coverProjection]
      exact congrArg (cochainMap f) hyx

/-- The identity induces the identity. -/
theorem hypercohomologyMap_id (q t : ℤ) (ε : ZMod 2) :
    hypercohomologyMap (𝟙 P) q t ε = LinearMap.id := by
  have hid : ∀ x : P.Cochain, cochainMap (𝟙 P) x = x := fun x => funext fun J => funext fun T => by
    rw [cochainMap_apply, id_linear]
    exact LinearMap.congr_fun
      (IsLocalizedModule.map_id (Submonoid.powers (coverFunction J)) (P.toLocal J)) _
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  exact congrArg Submodule.Quotient.mk (Subtype.ext (hid x))

/-- The map of a composite is the composite. -/
theorem hypercohomologyMap_comp (f : P ⟶ Q) (g : Q ⟶ R) (q t : ℤ) (ε : ZMod 2) :
    hypercohomologyMap (f ≫ g) q t ε =
      hypercohomologyMap g q t ε ∘ₗ hypercohomologyMap f q t ε := by
  have hc : ∀ x, cochainMap (f ≫ g) x = cochainMap g (cochainMap f x) := fun x =>
    funext fun J => funext fun T => by
      simp only [cochainMap_apply, comp_linear]
      exact localHom_comp J _ _ _
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  exact congrArg Submodule.Quotient.mk (Subtype.ext (hc x))

/-! ### Homogeneous projections -/

variable (P) in
/-- The parity of cochains is an involution. -/
theorem cochainParity_mul_self : P.cochainParity * P.cochainParity = 1 := by
  refine LinearMap.ext fun x => funext fun J => funext fun T => ?_
  rw [Module.End.mul_apply, cochainParity_apply, cochainParity_apply,
    LinearMap.map_smul_of_tower, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul,
    ← Module.End.mul_apply, ← LocalizedCech.localEnd_mul,
    show P.sign * P.sign = 1 from LinearMap.ext P.sign_sign, LocalizedCech.localEnd_one]
  rfl

variable (P) in
/-- The parity of cochains commutes with the torus. -/
theorem commute_cochainParity (s : StrongGroup Unit n 1) :
    Commute P.cochainParity (P.cochainTorus s) := by
  refine LinearMap.ext fun x => funext fun J => funext fun T => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, cochainParity_apply, cochainTorus_apply,
    cochainTorus_apply, cochainParity_apply, LinearMap.map_smul_of_tower,
    LinearMap.map_smul_of_tower]
  refine (congrArg _ (congrArg _ (congrArg _ ((localHom_localRep P.sign (c := 1)
    (fun m => by rw [one_smul, P.sign_rep]) (x J T)).trans (one_smul _ _))))).trans ?_
  rw [map_smul, smul_comm _ ((-1 : ℂ) ^ _) (P.localRep J _ _), smul_comm _ ((-1 : ℂ) ^ _)]
  rfl

variable (P) in
/-- **Cochains are sums of weight vectors.** -/
theorem iSup_weightVectors_cochainTorus : ⨆ χ, weightVectors P.cochainTorus χ = ⊤ := by
  classical
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x = ∑ J, ∑ T, Pi.single J (Pi.single T (x J T)) := by
    conv_lhs => rw [← Finset.univ_sum_single x]
    refine Finset.sum_congr rfl fun J _ => ?_
    conv_lhs => rw [← Finset.univ_sum_single (x J)]
    funext K U
    by_cases hK : K = J
    · subst hK
      simp [Finset.sum_apply]
    · simp [Finset.sum_apply, hK]
  rw [hx]
  refine sum_mem fun J _ => sum_mem fun T _ => ?_
  generalize x J T = v
  have hv : v ∈ ⨆ χ, weightVectors ((P.localRep J).comp (torusIncl Unit n 1)) χ :=
    (P.isRationalRep_localRep J).iSup_weightVectors ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem χ y hy =>
    refine Submodule.mem_iSup_of_mem
      (((Units.coeHom ℂ).comp ((((MonoidHom.snd ℂˣ ℂˣ).comp ((MonoidHom.snd (Fin 1 → Fin n → ℂˣ)
        (ℂˣ × ℂˣ)).comp (MonoidHom.snd Unit _)))⁻¹) ^ J.card * monomialWeight Unit T)) *
        χ.comp (MonoidHom.snd Unit _)) fun s => ?_
    funext K U
    rw [cochainTorus_apply]
    by_cases hK : K = J
    · subst hK
      by_cases hU : U = T
      · subst hU
        have h : P.localRep K (strongIncl Unit n 1 s) y = χ s.2 • y := by
          have := hy s.2
          rwa [MonoidHom.comp_apply, torusIncl, MonoidHom.comp_apply,
            show (MonoidHom.inr Unit _) s.2 = s from Prod.ext (Subsingleton.elim _ _) rfl] at this
        simp [Pi.single_eq_same, h, smul_smul, mul_assoc]
      · simp [hU]
    · simp [hK]
  | zero => simp
  | add y z _ _ hy hz =>
    rw [Pi.single_add, Pi.single_add]
    exact add_mem hy hz

variable (P) in
/-- The action of the torus and the parity. -/
abbrev signedTorus : StrongGroup Unit n 1 × ℤˣ →* Module.End ℂ P.Cochain :=
  signedAction P.cochainTorus P.cochainParity P.cochainParity_mul_self P.commute_cochainParity

variable (P) in
theorem iSup_weightVectors_signedTorus : ⨆ χ, weightVectors P.signedTorus χ = ⊤ :=
  iSup_weightVectors_signedAction _ _ _ P.iSup_weightVectors_cochainTorus

variable (n) in
/-- The sign as a character. -/
def signCharacter : StrongGroup Unit n 1 × ℤˣ →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp (MonoidHom.snd _ _)

variable (n) in
/-- The weight of `λ`. -/
def lambdaCharacter : StrongGroup Unit n 1 × ℤˣ →* ℂˣ :=
  (MonoidHom.fst ℂˣ ℂˣ).comp ((MonoidHom.snd (Fin 1 → Fin n → ℂˣ) (ℂˣ × ℂˣ)).comp
    ((MonoidHom.snd Unit _).comp (MonoidHom.fst _ _)))

variable (n) in
/-- The weight of `μ`. -/
def muCharacter : StrongGroup Unit n 1 × ℤˣ →* ℂˣ :=
  (MonoidHom.snd ℂˣ ℂˣ).comp ((MonoidHom.snd (Fin 1 → Fin n → ℂˣ) (ℂˣ × ℂˣ)).comp
    ((MonoidHom.snd Unit _).comp (MonoidHom.fst _ _)))

variable (n) in
/-- The character of the cochains of degree `q^q t^t` and parity `ε`. -/
def degreeCharacter (q t : ℤ) (ε : ZMod 2) : StrongGroup Unit n 1 × ℤˣ →* ℂ :=
  toCharacter (lambdaCharacter n ^ (-q) * muCharacter n ^ (-1 - t) *
    signCharacter n ^ (ε.val + 1))

/-- The value of the character of a degree. -/
theorem degreeCharacter_apply (q t : ℤ) (ε : ZMod 2) (s : StrongGroup Unit n 1) (u : ℤˣ) :
    degreeCharacter n q t ε (s, u) = (s.2.2.1 : ℂ) ^ (-q) * (s.2.2.2 : ℂ) ^ (-1 - t) *
      ((u : ℤ) : ℂ) ^ (ε.val + 1) := by
  simp [degreeCharacter, lambdaCharacter, muCharacter, signCharacter]

/-- The homogeneous cochains are the weight vectors on the cover. -/
theorem mem_gradedCochains_iff_weight {q t : ℤ} {ε : ZMod 2} {x : P.Cochain} :
    x ∈ P.gradedCochains q t ε ↔
      P.coverProjection x = x ∧ x ∈ weightVectors P.signedTorus (degreeCharacter n q t ε) := by
  rw [mem_gradedCochains_iff]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ => ?_, fun h => ⟨?_, fun s => ?_⟩⟩
  · rintro ⟨s, u⟩
    rw [degreeCharacter_apply]
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [signedTorus, signedAction_one_right, h2 s]
      simp
    · rw [signedTorus, signedAction_neg_one, Module.End.mul_apply, h1, map_smul, h2 s, smul_smul]
      simp [mul_comm]
  · have h' := h ((1 : StrongGroup Unit n 1), -1)
    rw [signedTorus, signedAction_neg_one, map_one, one_mul, degreeCharacter_apply] at h'
    simpa using h'
  · have h' := h (s, 1)
    rw [signedTorus, signedAction_one_right, degreeCharacter_apply] at h'
    simpa using h'

variable (P) in
/-- The projection on the homogeneous cochains of the cover. -/
def homogeneousProjection (q t : ℤ) (ε : ZMod 2) : Module.End ℂ P.Cochain :=
  P.coverProjection * weightProjection P.iSup_weightVectors_signedTorus (degreeCharacter n q t ε)

variable (P) in
/-- The restriction to the cover commutes with the torus and the parity. -/
theorem coverProjection_signedTorus (u : StrongGroup Unit n 1 × ℤˣ) (x : P.Cochain) :
    P.coverProjection (P.signedTorus u x) = P.signedTorus u (P.coverProjection x) := by
  obtain ⟨s, u⟩ := u
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [signedTorus, signedAction_one_right]
    funext J T
    by_cases hJ : J = ∅ <;> simp [coverProjection, cochainTorus_apply, hJ]
  · rw [signedTorus, signedAction_neg_one, Module.End.mul_apply, Module.End.mul_apply]
    funext J T
    by_cases hJ : J = ∅ <;> simp [coverProjection, cochainTorus_apply, cochainParity_apply, hJ]

/-- The projection has homogeneous values. -/
theorem homogeneousProjection_mem (q t : ℤ) (ε : ZMod 2) (x : P.Cochain) :
    P.homogeneousProjection q t ε x ∈ P.gradedCochains q t ε := by
  refine mem_gradedCochains_iff_weight.2 ⟨?_, ?_⟩
  · funext J T
    by_cases hJ : J = ∅ <;> simp [homogeneousProjection, coverProjection, hJ]
  · exact map_mem_weightVectors _ (fun u y => P.coverProjection_signedTorus u y)
      (weightProjection_mem _ _ x)

/-- The projection fixes the homogeneous cochains. -/
theorem homogeneousProjection_of_mem {q t : ℤ} {ε : ZMod 2} {x : P.Cochain}
    (hx : x ∈ P.gradedCochains q t ε) : P.homogeneousProjection q t ε x = x := by
  obtain ⟨h0, h1⟩ := mem_gradedCochains_iff_weight.1 hx
  rw [homogeneousProjection, Module.End.mul_apply, weightProjection_of_mem _ h1, h0]

variable (P) in
/-- The total differential intertwines up to the character of `t`. -/
theorem intertwinesUpTo_hyperDifferential :
    IntertwinesUpTo P.signedTorus P.signedTorus ((muCharacter n)⁻¹ * signCharacter n)
      P.hyperDifferential := by
  rintro ⟨s, u⟩ x
  have h1 := P.hyperDifferential_cochainTorus s
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [signedTorus, signedAction_one_right, h1, muCharacter, signCharacter, smul_smul]
  · simp [signedTorus, signedAction_neg_one, Module.End.mul_apply, h1,
      hyperDifferential_cochainParity, muCharacter, signCharacter, smul_smul]

/-- **The projections commute with the total differential.** -/
theorem hyperDifferential_homogeneousProjection {q t : ℤ} {ε : ZMod 2} {x : P.Cochain}
    (hx : ∀ T, x ∅ T = 0) :
    P.hyperDifferential (P.homogeneousProjection q t ε x) =
      P.homogeneousProjection q (t + 1) (ε + 1) (P.hyperDifferential x) := by
  have hcov : ∀ y : P.Cochain, (∀ T, y ∅ T = 0) → P.coverProjection y = y := fun y hy => by
    funext J T
    by_cases hJ : J = ∅
    · subst hJ
      simp [coverProjection, hy T]
    · simp [coverProjection, hJ]
  have hchar : toCharacter ((muCharacter n)⁻¹ * signCharacter n) * degreeCharacter n q t ε =
      degreeCharacter n q (t + 1) (ε + 1) := by
    refine MonoidHom.ext fun ⟨s, u⟩ => ?_
    rw [MonoidHom.mul_apply, degreeCharacter_apply, degreeCharacter_apply]
    have hμ : (s.2.2.2 : ℂ) ≠ 0 := Units.ne_zero _
    rw [show (-1 : ℤ) - t = -1 - (t + 1) + 1 by ring, zpow_add₀ hμ, zpow_one, pow_succ, pow_succ]
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp [muCharacter, signCharacter]
      field_simp
    · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_pow_val_add_one]
      simp [muCharacter, signCharacter]
      field_simp
  have hW : ∀ y : P.Cochain, P.coverProjection
      (weightProjection P.iSup_weightVectors_signedTorus (degreeCharacter n q t ε) y) =
      weightProjection P.iSup_weightVectors_signedTorus (degreeCharacter n q t ε)
        (P.coverProjection y) :=
    map_weightProjection _ _ _ (fun u y => P.coverProjection_signedTorus u y) _
  rw [homogeneousProjection, Module.End.mul_apply, hW, hcov x hx, homogeneousProjection,
    Module.End.mul_apply, P.intertwinesUpTo_hyperDifferential.map_weightProjection
      P.iSup_weightVectors_signedTorus P.iSup_weightVectors_signedTorus, hchar]
  refine (hcov _ fun T => ?_).symm
  rw [← hchar, ← P.intertwinesUpTo_hyperDifferential.map_weightProjection
    P.iSup_weightVectors_signedTorus P.iSup_weightVectors_signedTorus]
  refine P.hyperDifferential_empty (fun U => ?_) T
  rw [← hcov x hx, ← hW]
  simp [coverProjection]

/-- The projections commute with the maps of complexes. -/
theorem cochainMap_homogeneousProjection (f : P ⟶ Q) (q t : ℤ) (ε : ZMod 2) (x : P.Cochain) :
    cochainMap f (P.homogeneousProjection q t ε x) =
      Q.homogeneousProjection q t ε (cochainMap f x) := by
  rw [homogeneousProjection, Module.End.mul_apply, cochainMap_coverProjection, homogeneousProjection,
    Module.End.mul_apply, map_weightProjection P.iSup_weightVectors_signedTorus
      Q.iSup_weightVectors_signedTorus (cochainMap f) ?_]
  rintro ⟨s, u⟩ y
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [signedTorus, signedAction_one_right, cochainMap_cochainTorus]
  · simp [signedTorus, signedAction_neg_one, Module.End.mul_apply, cochainMap_cochainTorus,
      cochainMap_cochainParity]

end OblomkovRozansky.PeriodicComplex
