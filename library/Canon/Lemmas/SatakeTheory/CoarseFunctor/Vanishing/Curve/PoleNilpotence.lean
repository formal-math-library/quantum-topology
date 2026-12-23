import Canon.Lemmas.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.Derivations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.GluedExact
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.PoleModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.Poles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.Union
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TensorNilpotence

/-!
# Zeros and poles along the complement of an affine open of a curve

Let crystals on a curve act on a triangulated category by exact functors `T X` with right adjoints
`R X`, and let `N n` be the crystals of operators with poles of order at most `n` along the
complement of an affine open. If they and their right adjoints keep compact objects, the map from a
compact object `y` to `R (N (-n)) (T (N n) y)` is nilpotent for large `n`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_toIterate_poleModules_eq_zero`
-/

universe u v₁ v₂ u₁ u₂ t t'

open AlgebraicGeometry CategoryTheory Limits Pretriangulated Triangulated.CompactThick
open ClassicalLanglands DerivedGeometry DerivedGeometry.SmoothCrystals

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- The iterates of a natural map from the identity lead to those of its composites. -/
theorem exists_toIterate_comp {C : Type*} [Category C] {P Q : C ⥤ C} (u : 𝟭 C ⟶ P) (m : P ⟶ Q)
    (y : C) (n : ℕ) : ∃ κ : iterateObj P y n ⟶ iterateObj Q y n,
      toIterate u y n ≫ κ = toIterate (u ≫ m) y n := by
  induction n with
  | zero => exact ⟨𝟙 y, Category.comp_id _⟩
  | succ n ih =>
    obtain ⟨κ, hκ⟩ := ih
    let v : iterateObj P y n ⟶ P.obj (iterateObj P y n) := u.app _
    have h : κ ≫ (u ≫ m).app _ = v ≫ m.app _ ≫ Q.map κ :=
      ((u ≫ m).naturality κ).trans (Category.assoc _ _ _)
    exact ⟨m.app _ ≫ Q.map κ, (Category.assoc _ _ _).trans (congr(toIterate u y n ≫ $h).symm.trans
      ((Category.assoc _ _ _).symm.trans congr($hκ ≫ _)))⟩

/-- A natural map with a vanishing iterate on an object has vanishing higher iterates. -/
theorem toIterate_eq_zero_of_le {C : Type*} [Category C] [Preadditive C] {P : C ⥤ C}
    {u : 𝟭 C ⟶ P} {y : C} {n m : ℕ} (h : n ≤ m) (hn : toIterate u y n = 0) :
    toIterate u y m = 0 := by
  induction h with
  | refl => exact hn
  | step _ ih => exact congr($ih ≫ u.app _).trans zero_comp

/-- Multiplication by a natural number, on the integers. -/
abbrev mulFunctor (K : ℕ) : ℤ ⥤ ℤ where
  obj a := K * a
  map g := homOfLE (mul_le_mul_of_nonneg_left (leOfHom g) (Int.natCast_nonneg K))

/-- The maps for a sequence are nilpotent if those for its multiples are. -/
theorem toIterate_poleMap_eq_zero {C D : Type*} [Category C] [Category D] [Preadditive C]
    {T : D ⥤ C ⥤ C} {R : D → C ⥤ C} (adj : ∀ X, T.obj X ⊣ R X) {N : ℤ ⥤ D} {K n₀ : ℕ}
    (hK : 0 < K) {y : C} (h : toIterate (poleMap adj (mulFunctor K ⋙ N) n₀) y n₀ = 0) {n : ℕ}
    (hn : K * n₀ ≤ n) : toIterate (poleMap adj N n) y n = 0 := by
  have hKn : (K : ℤ) * n₀ ≤ n := by exact_mod_cast hn
  obtain ⟨μ, hμ⟩ := exists_unitMap_comp adj
    (N.map (homOfLE ((neg_le_neg hKn).trans_eq (mul_neg _ _).symm) : -(n : ℤ) ⟶ K * -n₀))
    ((mulFunctor K ⋙ N).map (homOfLE ((neg_nonpos.2 n₀.cast_nonneg).trans n₀.cast_nonneg)))
    (N.map (homOfLE hKn))
  have e : poleMap adj (mulFunctor K ⋙ N) n₀ ≫ μ = poleMap adj N n :=
    hμ.trans (congrArg (unitMap adj) (congr(N.map _ ≫ $((N.map_comp _ _).symm)).trans
      (N.map_comp _ _).symm))
  obtain ⟨κ, hκ⟩ := exists_toIterate_comp (poleMap adj (mulFunctor K ⋙ N) n₀) μ y n₀
  rw [e, h, zero_comp] at hκ
  exact toIterate_eq_zero_of_le ((Nat.le_mul_of_pos_left n₀ hK).trans hn) hκ.symm

section Powers

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W₀ W₁ : X.left.Opens}
  {s : Γ(X.left, W₁)} (hs : W₀ ⊓ W₁ ≤ X.left.basicOpen s)

theorem polePower_natCast (n : ℕ) :
    polePower hs n = resOperators inf_le_right (functionOperator W₁ (s ^ n)) := by
  rw [map_pow, map_pow, polePower, zpow_natCast]
  rfl

/-- Functions on the two opens that differ by a power of `s` respect the gluing. -/
theorem functionOperator_mul_polePower {a b : ℤ} {n : ℕ} (h : b = a + n) {f : Γ(X.left, W₀)}
    {g : Γ(X.left, W₁)} (hfg : restrictSections X inf_le_left f *
      restrictSections X (inf_le_right : W₀ ⊓ W₁ ≤ W₁) (s ^ n) =
        restrictSections X inf_le_right g) :
    resOperators inf_le_left (functionOperator W₀ f) * polePower hs b =
      polePower hs a * resOperators inf_le_right (functionOperator W₁ g) := by
  have e : polePower hs b = polePower hs a *
      resOperators inf_le_right (functionOperator W₁ (s ^ n)) := by
    rw [← polePower_natCast hs, h, polePower, zpow_add]
    rfl
  have e' : Commute (resOperators (inf_le_left : W₀ ⊓ W₁ ≤ W₀) (functionOperator W₀ f))
      (polePower hs a) := by
    refine Commute.units_zpow_right ?_ a
    change _ * resOperators _ _ = resOperators _ _ * _
    rw [resOperators_functionOperator, resOperators_functionOperator, ← map_mul, mul_comm, map_mul]
  rw [e, ← mul_assoc, e'.eq, mul_assoc, resOperators_functionOperator,
    resOperators_functionOperator, resOperators_functionOperator, ← map_mul, hfg]

/-- A function off the zeros of `s` has finite poles. -/
theorem exists_mul_restrictSections_pow_eq (h₁ : IsAffineOpen W₁) {V : X.left.Opens}
    (hV : X.left.basicOpen s = V) (h : V ≤ W₁) (f : Γ(X.left, V)) :
    ∃ (n : ℕ) (g : Γ(X.left, W₁)),
      f * restrictSections X h (s ^ n) = restrictSections X h g := by
  let _ := (X.left.presheaf.map (homOfLE h).op).hom.toAlgebra
  have := h₁.isLocalization_of_eq_basicOpen s (homOfLE h) hV.symm
  obtain ⟨⟨g, _, n, rfl⟩, hg⟩ := IsLocalization.surj (Submonoid.powers s) f
  exact ⟨n, g, hg⟩

end Powers

section Action

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [X.left.IsSeparated] {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)

theorem timesOperator_self_comp (P Q : OperatorsOn W₀) :
    timesOperator h₀ h₀ le_rfl P ≫ timesOperator h₀ h₀ le_rfl Q =
      timesOperator h₀ h₀ le_rfl (P * Q) := by
  rw [timesOperator_comp, ringRes_self]

/-- Functions on an affine open act on the operators there, extended to the scheme. -/
def functionAction {D : Type*} [Category D] [Preadditive D] (Λ : DModule X ⥤ D) [Λ.Additive] :
    Γ(X.left, W₀) →+* End (Λ.obj (extendOperators h₀)) :=
  RingHom.mk'
    { toFun r := Λ.map (timesOperator h₀ h₀ le_rfl (functionOperator W₀ r))
      map_one' := by rw [map_one, timesOperator_one, Λ.map_id]; rfl
      map_mul' r r' := by
        rw [mul_comm, map_mul, ← timesOperator_self_comp, Λ.map_comp]
        rfl }
    fun r r' ↦ by
      change Λ.map _ = Λ.map _ + Λ.map _
      rw [map_add, timesOperator_add, Λ.map_add]

/-- Commutators of operators with functions, in the action on the extended operators. -/
theorem mul_functionAction {D : Type*} [Category D] [Preadditive D] {Λ : DModule X ⥤ D}
    [Λ.Additive] {P : OperatorsOn W₀} {r r' : Γ(X.left, W₀)}
    (h : P * functionOperator W₀ r = functionOperator W₀ r * P + functionOperator W₀ r')
    {d : End (Λ.obj (extendOperators h₀))} (hd : d = -Λ.map (timesOperator h₀ h₀ le_rfl P)) :
    d * functionAction h₀ Λ r = functionAction h₀ Λ r * d + functionAction h₀ Λ r' := by
  change Λ.map _ ≫ d = d ≫ Λ.map _ + Λ.map _
  rw [hd, Preadditive.comp_neg, Preadditive.neg_comp, ← Λ.map_comp, ← Λ.map_comp,
    timesOperator_self_comp, timesOperator_self_comp, h, timesOperator_add, Λ.map_add]
  abel

/-- Squares of maps between glued modules commute if those of operators do. -/
theorem gluedMap_comm {σ σ' τ τ' : OperatorsOn (W₀ ⊓ W₁)} {P₀ P₀' Q₀ : OperatorsOn W₀}
    {P₁ P₁' Q₁ : OperatorsOn W₁} (h : P₀ * Q₀ = Q₀ * P₀') (h' : P₁ * Q₁ = Q₁ * P₁')
    (e₁ : resOperators inf_le_left P₀ * σ' = σ * resOperators inf_le_right P₁)
    (e₂ : resOperators inf_le_left Q₀ * τ' = σ' * resOperators inf_le_right Q₁)
    (e₃ : resOperators inf_le_left Q₀ * τ = σ * resOperators inf_le_right Q₁)
    (e₄ : resOperators inf_le_left P₀' * τ' = τ * resOperators inf_le_right P₁') :
    gluedMap h₀ h₁ e₁ ≫ gluedMap h₀ h₁ e₂ = gluedMap h₀ h₁ e₃ ≫ gluedMap h₀ h₁ e₄ := by
  refine glued_hom_ext h₀ h₁ ?_ ?_
  · simp only [Category.assoc, gluedMap_fst, gluedMap_fst_assoc, timesOperator_self_comp, h]
  · simp only [Category.assoc, gluedMap_snd, gluedMap_snd_assoc, timesOperator_self_comp, h']

end Action

/-- **Zeros and poles along the complement of an affine open of a curve act alike up to nilpotent
maps.** The functor `Λ` takes D-modules on the curve to `D`, the function `s` cuts out the
complement, and `t` has a pole of order `m` there and no other zero on `W₁`. -/
theorem exists_toIterate_poleModules_eq_zero
    {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [SmoothOfRelativeDimension 1 X.hom] [X.left.IsSeparated] [AlgebraicGeometry.IsIntegral X.left]
    {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasCoproducts.{u} C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasCoproducts.{u} D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {T : D ⥤ C ⥤ C} [∀ M, (T.flip.obj M).CommShift ℤ] [∀ M, (T.flip.obj M).IsTriangulated]
    [∀ M, PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (T.flip.obj M)]
    {R : D → C ⥤ C} [∀ X, (R X).CommShift ℤ] [∀ X, (R X).IsTriangulated] (adj : ∀ X, T.obj X ⊣ R X)
    {κ : Type t'} {E : κ → Type t} [∀ i, Ring (E i)] [∀ i, IsNoetherianRing (E i)]
    {H : ∀ i, C ⥤ ModuleCat.{t} (E i)} [∀ i, (H i).IsHomological]
    [∀ i, PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (H i)]
    (hE : ∀ i (n : ℕ), n ≠ 0 → IsUnit (n : E i))
    (hH : ∀ M, (∀ i, IsZero ((H i).obj M)) → IsZero M)
    (hfin : ∀ i M, factorsFiniteSums.{u} C M → Module.Finite (E i) ((H i).obj M))
    (hW : W₀ ⊔ W₁ = ⊤) (hne : (W₀ ⊓ W₁ : X.left.Opens) ≠ ⊥)
    {s : Γ(X.left, W₁)} (hs : X.left.basicOpen s = W₀ ⊓ W₁)
    {t : Γ(X.left, W₀)} {m : ℕ} (hm : m ≠ 0) {v : Γ(X.left, W₁)} (hv : IsUnit v)
    (ht : restrictSections X inf_le_left t *
      restrictSections X (inf_le_right : W₀ ⊓ W₁ ≤ W₁) (s ^ m) = restrictSections X inf_le_right v)
    {Λ : DModule X ⥤ D} [Λ.Additive] [PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) Λ]
    (hΛ : ∀ S : ShortComplex (DModule X), S.ShortExact →
      ∃ δ, Triangle.mk (Λ.map S.f) (Λ.map S.g) δ ∈ distTriang D)
    [∀ a, PreservesColimitsOfShape (Discrete (ULift.{u} ℕ))
      (R (Λ.obj ((poleModules hs.ge h₀ h₁).obj a)))]
    (hT : ∀ a M, factorsFiniteSums.{u} C M →
      factorsFiniteSums.{u} C ((T.obj (Λ.obj ((poleModules hs.ge h₀ h₁).obj a))).obj M))
    (hR : ∀ a M, factorsFiniteSums.{u} C M →
      factorsFiniteSums.{u} C ((R (Λ.obj ((poleModules hs.ge h₀ h₁).obj a))).obj M))
    {y : C} (hy : factorsFiniteSums.{u} C y) :
    ∃ n₀, ∀ n ≥ n₀, toIterate (poleMap adj (poleModules hs.ge h₀ h₁ ⋙ Λ) n) y n = 0 := by
  let _ : Algebra k Γ(X.left, W₀) := sectionsAlgebra X W₀
  obtain ⟨l, θ, f, P, hθ, hP⟩ := exists_sum_derivation_eq_one h₀
  -- the functions have poles of bounded order
  choose a g hg using fun i ↦ exists_mul_restrictSections_pow_eq h₁ hs inf_le_right
    (restrictSections X inf_le_left (f i))
  let j := ∑ i, a i + 1
  let K := m * j
  have hK (i : Fin l) : a i ≤ K :=
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero hm))
  have hK₀ : 0 < K := Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.succ_pos _)
  have hs' := hs.ge
  let M := mulFunctor K
  let L := M ⋙ poleModules hs.ge h₀ h₁ ⋙ Λ
  have hf (i : Fin l) (b : ℤ) : resOperators inf_le_left (functionOperator W₀ (f i)) *
      polePower hs' (K * b) = polePower hs' (K * (b - 1)) *
        resOperators inf_le_right (functionOperator W₁ (g i * s ^ (K - a i))) := by
    refine functionOperator_mul_polePower hs' (n := K) (by ring) ?_
    rw [map_mul, ← hg, mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_of_le (hK i)]
  let F (i : Fin l) : predFunctor ⋙ L ⟶ L :=
    { app b := Λ.map (gluedMap h₀ h₁ (hf i b))
      naturality b b' φ := (Λ.map_comp _ _).symm.trans ((congrArg Λ.map
        (gluedMap_comm h₀ h₁ (Commute.one_left _) (by
            rw [show M.obj (predFunctor.obj b') - M.obj (predFunctor.obj b) = M.obj b' - M.obj b by
              change K * (b' - 1) - K * (b - 1) = K * b' - K * b; ring]
            exact (Commute.all _ _).map (functionOperator W₁))
          (polePower_mul hs' (leOfHom (M.map (predFunctor.map φ)))) (hf i b') (hf i b)
          (polePower_mul hs' (leOfHom (M.map φ))))).trans (Λ.map_comp _ _)) }
  have hj : restrictSections X inf_le_left (t ^ j) *
      restrictSections X (inf_le_right : W₀ ⊓ W₁ ≤ W₁) (s ^ K) =
        restrictSections X inf_le_right (v ^ j) := by
    rw [map_pow, map_pow _ v, ← ht, mul_pow, ← map_pow _ (s ^ m), ← pow_mul]
  have hS (b : ℕ) : resOperators inf_le_left (functionOperator W₀ (t ^ j)) *
      polePower hs' (K * (b + 1 : ℕ)) = polePower hs' (K * b) *
        resOperators inf_le_right (functionOperator W₁ (v ^ j)) :=
    functionOperator_mul_polePower hs' (n := K) (by push_cast; ring) hj
  let S (b : ℕ) : L.obj b ⟶ L.obj (b + 1 : ℕ) := Λ.map (gluedMap h₀ h₁ (hS b))
  let τ := timesOperator h₀ h₀ le_rfl (functionOperator W₀ (t ^ j))
  have hz (b : ℕ) : gluedMap h₀ h₁ (hS b) ≫ gluedFst h₀ h₁ _ ≫ cokernel.π τ = 0 := by
    rw [gluedMap_fst_assoc, cokernel.condition, comp_zero]
  have htj : t ^ j ≠ 0 := by
    intro h0
    have : Nonempty (W₀ ⊓ W₁ : X.left.Opens) :=
      ((TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 hne).to_subtype
    rw [h0, map_zero, zero_mul] at hj
    exact not_isUnit_zero (hj ▸ (hv.pow j).map (restrictSections X inf_le_right))
  have hex (b : ℕ) := hΛ _ (shortExact_gluedMap_of_isUnit_snd h₀ h₁ hW (Units.isUnit _)
    (Units.isUnit _) (hS b) htj (hv.pow j) (hz b))
  let r (b : ℕ) : L.obj b ⟶ Λ.obj (cokernel τ) := Λ.map (gluedFst h₀ h₁ _ ≫ cokernel.π τ)
  have hr (b : ℕ) : nextMap L b ≫ r (b + 1) = r b :=
    (Λ.map_comp _ _).symm.trans (congrArg Λ.map ((Category.assoc _ _ _).symm.trans
      congr($((poleCocone hs' h₀ h₁).w (M.map _)) ≫ _)))
  let c (b : ℕ) : (poleModules hs' h₀ h₁).obj (K * b) ⟶ extendOperators h₀ := gluedFst h₀ h₁ _
  have (b : ℕ) : Mono (c b) := mono_gluedFst h₀ h₁ hne _
  have hepi (σ : ULift.{u} ℕ → OperatorsOn (W₀ ⊓ W₁))
      (hσ : σ = fun n ↦ resOperators inf_le_right (mulOn X W₁ ((s ^ K) ^ n.down))) :
      Epi (Sigma.desc fun n ↦ gluedFst h₀ h₁ (σ n)) := by
    subst hσ
    exact epi_desc_gluedFst h₀ h₁ hW ((X.left.basicOpen_pow s hK₀).trans hs)
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := ⟨by
    rw [← TopologicalSpace.Opens.coe_top, ← hW]
    exact h₀.isCompact.union h₁.isCompact⟩
  have : IsNoetherian X.left := {}
  have hc := exists_telescopeMap_distinguished (fun b : ℕ ↦ (poleModules hs' h₀ h₁).obj (K * b))
    (fun b ↦ (poleModules hs' h₀ h₁).map (M.map (homOfLE (Int.ofNat_le.2 b.le_succ))))
    c (fun b ↦ (poleCocone hs' h₀ h₁).w (M.map _))
    (hepi (fun n ↦ polePower hs' (K * n.down)) (funext fun n ↦ by
      rw [← pow_mul]
      exact_mod_cast polePower_natCast hs' (K * n.down))) hΛ
  let d (i : Fin l) : End (Λ.obj (extendOperators h₀)) :=
    -Λ.map (timesOperator h₀ h₀ le_rfl (P i))
  let θ' (i : Fin l) : Derivation ℤ Γ(X.left, W₀) Γ(X.left, W₀) := (θ i).restrictScalars ℤ
  have hd (i : Fin l) (r : Γ(X.left, W₀)) : d i * functionAction h₀ Λ r =
      functionAction h₀ Λ r * d i + functionAction h₀ Λ (θ' i r) :=
    mul_functionAction h₀ (hP i r) rfl
  have hθ' : Ideal.span (Set.range fun i ↦ θ' i (f i)) = ⊤ :=
    (Ideal.eq_top_iff_one _).2 (hθ ▸ sum_mem fun i _ ↦ Ideal.subset_span ⟨i, rfl⟩)
  have (b : ℤ) : PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (R (L.obj b)) :=
    inferInstanceAs (PreservesColimitsOfShape _ (R (Λ.obj ((poleModules hs' h₀ h₁).obj (K * b)))))
  have hZ (N : C) (hN : factorsFiniteSums.{u} C N) :
      factorsFiniteSums.{u} C ((T.obj (Λ.obj (cokernel τ))).obj N) := by
    obtain ⟨δ, hδ⟩ := hex 0
    exact (factorsFiniteSums.{u} C).ext_of_isTriangulatedClosed₃ _
      ((T.flip.obj N).map_distinguished _ hδ) (hT _ _ hN) (hT _ _ hN)
  obtain ⟨n₀, hn₀⟩ : ∃ n₀,
      toIterate (poleMap adj (mulFunctor K ⋙ poleModules hs' h₀ h₁ ⋙ Λ) n₀) y n₀ = 0 :=
    exists_toIterate_poleMap_eq_zero adj hE hH hfin (N := L) (fun b ↦ hT (K * b))
    (fun b ↦ hR (K * b)) ((Λ.mapCocone (poleCocone hs' h₀ h₁)).whisker M)
    (j := functionAction h₀ Λ) hd hθ' (F := F) (fun i b ↦ (Λ.map_comp _ _).symm.trans
      ((congrArg Λ.map (gluedMap_fst h₀ h₁ (hf i b))).trans (Λ.map_comp _ _))) (t := t ^ j) (S := S)
    (fun b ↦ (Λ.map_comp _ _).symm.trans
      ((congrArg Λ.map (gluedMap_fst h₀ h₁ (hS b))).trans (Λ.map_comp _ _)))
    (Z := Λ.obj (cokernel τ)) hZ hr hex hc hy
  exact ⟨K * n₀, fun n hn ↦ toIterate_poleMap_eq_zero adj hK₀ hn₀ hn⟩

end SatakeTheory.CoarseFunctor
