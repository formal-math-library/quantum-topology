/-
Horizontal reductions of a torsor on a curve extend from the generic point.
-/
import Canon.Lemmas.AffineGroup.Torsor.HomInjective
import Canon.Lemmas.AffineGroup.Torsor.Order
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Along
import Canon.Lemmas.MainEquivalence.Separated.StableModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PuncturedChart

/-!
# Extension of horizontal reductions from the generic point

Let `S` be a Dedekind domain with a derivation that keeps no proper non-zero ideal, for example the
functions on a smooth affine curve in characteristic zero.  A torsor of a group over `S` with a
connection has at the generic point a reduction to a closed subgroup.  If the connection keeps the
functions that vanish on it, then the closure of the reduction is a torsor of the subgroup over `S`
with a connection.

## Main results

* `MainEquivalence.exists_isConnectionOver_of_surjective`: connections descend to reductions.
* `MainEquivalence.exists_reduction_of_forall_exists`: closures of reductions.
* `MainEquivalence.exists_reduction_of_homAlong`: horizontal reductions extend.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral RightComodule RightComodule.IsAlgebraCoaction
open scoped TensorProduct nonZeroDivisors

namespace MainEquivalence

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {S E : Type u} [CommRing S] [Algebra k S] [Field E]
  [Algebra k E] {T : AffineTorsor k H S} {V : AffineTorsor k H' E}

section Regular

variable [Algebra.FiniteType k H] [IsNoetherianRing S] [IsDomain S] [Algebra S E]
  [IsScalarTower k S E] [IsFractionRing S E] {d : Derivation k S S} {δ : Derivation k T.A T.A}

/-- A rational function on the base that is a function on a horizontal reduction is regular. -/
private theorem exists_algebraMap_eq_of_homAlong
    (hd : ∀ I : Ideal S, I ≠ ⊥ → (∀ a ∈ I, d a ∈ I) → I = ⊤) (hδ : T.IsConnectionOver d δ)
    (u : HomAlong π (IsScalarTower.toAlgHom k S E) T V)
    (hu : ∀ a, u.toAlgHom a = 0 → u.toAlgHom (δ a) = 0) {a : T.A} {e : E}
    (hae : u.toAlgHom a = algebraMap E V.A e) : ∃ s, algebraMap S E s = e := by
  obtain ⟨M, hM, haM, hδM⟩ := exists_fg_forall_derivation_mem hδ a
  obtain ⟨D, hD⟩ := SatakeTheory.CoarseFunctor.exists_derivation_fractionRing (K := E) d
  have := V.isTorsor.faithfullyFlat
  let _ : Algebra S V.A := ((algebraMap E V.A).comp (algebraMap S E)).toAlgebra
  have : IsScalarTower S E V.A := .of_algebraMap_eq fun _ => rfl
  let f : T.A →ₐ[S] V.A := { u.toAlgHom.toRingHom with commutes' := u.map_algebraMap }
  let ι : E →ₗ[S] V.A := (Algebra.linearMap E V.A).restrictScalars S
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective E V.A
  let N : Submodule S E := (M.map f.toLinearMap).comap ι
  have hN : N.FG := by
    have : IsNoetherian S (M.map f.toLinearMap) := isNoetherian_of_fg_of_noetherian _ (hM.map _)
    refine Submodule.fg_of_fg_map_injective ι hι ?_
    exact Submodule.FG.of_le (hM.map _) (Submodule.map_comap_le _ _)
  have hND : ∀ x ∈ N, D x ∈ N := fun x hx => by
    obtain ⟨b, hb, hbx⟩ := hx
    refine ⟨δ b, hδM b hb, ?_⟩
    obtain ⟨s, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := S) x
    have ht0 : algebraMap S E t ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ht
    have h1 : u.toAlgHom (algebraMap S T.A t * b - algebraMap S T.A s) = 0 := by
      have hb' : u.toAlgHom b = algebraMap E V.A (algebraMap S E s / algebraMap S E t) := hbx
      rw [map_sub, map_mul, u.map_algebraMap, u.map_algebraMap, hb', ← map_mul, ← map_sub]
      simp [mul_div_cancel₀, ht0]
    have h2 := hu _ h1
    rw [map_sub, Derivation.leibniz, hδ.apply_algebraMap, hδ.apply_algebraMap, smul_eq_mul,
      smul_eq_mul, map_sub, map_add, map_mul, map_mul, u.map_algebraMap, u.map_algebraMap,
      u.map_algebraMap, show u.toAlgHom b = algebraMap E V.A (algebraMap S E s / algebraMap S E t)
        from hbx] at h2
    simp only [IsScalarTower.coe_toAlgHom'] at h2
    have h3 : D (algebraMap S E s / algebraMap S E t) * algebraMap S E t =
        algebraMap S E (d s) - (algebraMap S E s / algebraMap S E t) * algebraMap S E (d t) := by
      have h4 := congrArg D (div_mul_cancel₀ (algebraMap S E s) ht0)
      rw [Derivation.leibniz, hD, hD, smul_eq_mul, smul_eq_mul] at h4
      rw [← h4]
      ring
    refine ((isUnit_iff_ne_zero.2 ht0).map (algebraMap E V.A)).mul_left_injective ?_
    change u.toAlgHom (δ b) * _ = algebraMap E V.A (D _) * _
    rw [← map_mul, h3, map_sub, map_mul]
    linear_combination h2
  obtain ⟨s, hs, hsN⟩ := FractionalIdeal.isFractional_of_fg (S := S⁰) hN
  let J : Ideal S :=
    { carrier := {b | ∀ x ∈ N, ∃ r, algebraMap S E r = algebraMap S E b * x}
      zero_mem' := fun x _ => ⟨0, by simp⟩
      add_mem' := fun {b b'} hb hb' x hx => by
        obtain ⟨r, hr⟩ := hb x hx
        obtain ⟨r', hr'⟩ := hb' x hx
        exact ⟨r + r', by rw [map_add, hr, hr', map_add, add_mul]⟩
      smul_mem' := fun c b hb x hx => by
        obtain ⟨r, hr⟩ := hb x hx
        exact ⟨c * r, by rw [map_mul, hr, smul_eq_mul, map_mul, mul_assoc]⟩ }
  have hJ : J = ⊤ := by
    refine hd J (fun h => nonZeroDivisors.ne_zero hs ?_) fun b hb x hx => ?_
    · rw [← Submodule.mem_bot S, ← h]
      intro x hx
      obtain ⟨r, hr⟩ := hsN x hx
      exact ⟨r, by rw [hr, Algebra.smul_def]⟩
    · obtain ⟨r, hr⟩ := hb x hx
      obtain ⟨r', hr'⟩ := hb (D x) (hND x hx)
      refine ⟨d r - r', ?_⟩
      have h := congrArg D hr
      rw [Derivation.leibniz, hD, hD, smul_eq_mul, smul_eq_mul] at h
      rw [map_sub, h, hr']
      ring
  have h1 : (1 : S) ∈ J := hJ ▸ trivial
  obtain ⟨r, hr⟩ := h1 e ⟨a, haM, hae⟩
  exact ⟨r, by rw [hr, map_one, one_mul]⟩

end Regular

section Range

variable [Algebra S V.A] [IsScalarTower k S V.A] {f : T.A →ₐ[S] V.A}

variable (f π) in
/-- The map onto the image, with coefficients. -/
private def rangeTensor : T.A ⊗[k] H →ₐ[k] f.range ⊗[k] H' :=
  Algebra.TensorProduct.map (f.rangeRestrict.restrictScalars k) (π : H →ₐ[k] H')

variable (f) in
/-- The inclusion of the image, with coefficients. -/
private def rangeInclusion : f.range ⊗[k] H' →ₐ[k] V.A ⊗[k] H' :=
  Algebra.TensorProduct.map (f.range.val.restrictScalars k) (AlgHom.id k H')

variable (f) in
private theorem injective_rangeInclusion : Function.Injective (rangeInclusion f) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := H')
    (f.range.val.restrictScalars k).toLinearMap Subtype.val_injective

variable (hf : ∀ a, V.coaction.coact (f a) =
    Algebra.TensorProduct.map (f.restrictScalars k) (π : H →ₐ[k] H') (T.coaction.coact a))

include hf in
private theorem rangeInclusion_rangeTensor (a : T.A) :
    rangeInclusion f (rangeTensor π f (T.coaction.coact a)) = V.coaction.coact (f a) := by
  rw [hf, rangeInclusion, rangeTensor, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
  rfl

include hf in
private theorem isStable_range :
    V.coaction.IsStable (Subalgebra.toSubmodule (f.range.restrictScalars k)) := by
  suffices h : ∀ x ∈ f.range, V.coaction.coact x ∈ (rangeInclusion f).range from
    fun x hx => h x hx
  rintro _ ⟨a, rfl⟩
  exact ⟨_, rangeInclusion_rangeTensor hf a⟩

/-- The coaction on the image. -/
private abbrev rangeComodule : RightComodule k H' ↥f.range :=
  V.isAlgebraCoaction.restrict (f.range.restrictScalars k) (isStable_range hf)

private theorem isAlgebraCoaction_rangeComodule : (rangeComodule hf).IsAlgebraCoaction :=
  V.isAlgebraCoaction.isAlgebraCoaction_restrict _ _

private theorem coact_val_rangeComodule (x : f.range) :
    rangeInclusion f ((rangeComodule hf).coact x) = V.coaction.coact (x : V.A) :=
  (V.isAlgebraCoaction.isEquivariant_val _ (isStable_range hf)).apply x

variable [Algebra S E] [IsScalarTower S E V.A] [IsFractionRing S E] [IsDedekindDomain S]
  (hadm : ∀ a e, f a = algebraMap E V.A e → ∃ s, algebraMap S E s = e)

include hadm

omit [IsScalarTower k S V.A] in
private theorem faithfullyFlat_range : Module.FaithfullyFlat S f.range := by
  have hV := V.isTorsor.faithfullyFlat
  have : Nontrivial V.A := (FaithfulSMul.algebraMap_injective E V.A).nontrivial
  have := IsLocalization.flat E S⁰
  have : Module.Flat S V.A := .trans S E V.A
  have : Module.IsTorsionFree S f.range :=
    Subtype.val_injective.moduleIsTorsionFree (N := V.A) _ fun _ _ => rfl
  refine { submodule_ne_top := fun m hm h => ?_ }
  have hm0 : m ≠ ⊥ := by
    rintro rfl
    rw [Submodule.bot_smul] at h
    exact bot_ne_top h
  obtain ⟨x, hx, hx1⟩ := FractionalIdeal.exists_notMem_one_of_ne_bot (K := E) hm0 hm.ne_top
  have h1 : ∀ w : f.range, algebraMap E V.A x * w ∈ f.range := fun w => by
    have hw : w ∈ m • (⊤ : Submodule S f.range) := by
      rw [h]
      trivial
    refine Submodule.smul_induction_on hw (fun s hs w _ => ?_) fun w w' hw hw' => ?_
    · obtain ⟨r, hr⟩ := FractionalIdeal.mem_one_iff _ |>.1
        ((FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.2 hm0)).1 hx
          (algebraMap S E s) (FractionalIdeal.mem_coeIdeal_of_mem _ hs))
      have : algebraMap E V.A x * ((s • w : f.range) : V.A) = r • (w : V.A) := by
        rw [SetLike.val_smul, Algebra.smul_def, Algebra.smul_def, ← mul_assoc,
          IsScalarTower.algebraMap_apply S E V.A, IsScalarTower.algebraMap_apply S E V.A r, hr,
          map_mul]
      rw [this]
      exact f.range.smul_mem w.2 r
    · rw [AddMemClass.coe_add, mul_add]
      exact add_mem hw hw'
  obtain ⟨a, ha⟩ := h1 1
  refine hx1 ((FractionalIdeal.mem_one_iff _).2 (hadm a x ?_))
  exact ha.trans (mul_one _)

private theorem isTorsor_range (hπ : Function.Surjective π) :
    (isAlgebraCoaction_rangeComodule hf).IsTorsor S := by
  have hff := faithfullyFlat_range hadm
  have hV := V.isTorsor.faithfullyFlat
  have hj := injective_rangeInclusion (H' := H') f
  have hinv : (rangeComodule hf).IsInvariantOver S := fun s => by
    refine mem_invariants.2 (hj ?_)
    rw [coact_val_rangeComodule]
    show V.coaction.coact (algebraMap S V.A s) = algebraMap S V.A s ⊗ₜ 1
    rw [IsScalarTower.algebraMap_apply S E V.A, mem_invariants.1 (V.isTorsor.isInvariantOver _)]
  refine ⟨hinv, hff, fun x y hxy => ?_, fun z => ?_⟩
  · have := IsLocalization.flat E S⁰
    have : Module.Flat S V.A := .trans S E V.A
    have h1 : Function.Injective (TensorProduct.map f.range.val.toLinearMap
        f.range.val.toLinearMap) :=
      TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective Subtype.val_injective
    have := IsLocalization.tensorProduct_compatibleSMul S⁰ E V.A V.A
    let q := Algebra.TensorProduct.equivOfCompatibleSMul S E S V.A V.A
    have h2 : ∀ z : f.range ⊗[S] f.range, rangeInclusion f
        ((isAlgebraCoaction_rangeComodule hf).relShear hinv z) =
          V.isAlgebraCoaction.relShear V.isTorsor.isInvariantOver (q.symm
            (TensorProduct.map f.range.val.toLinearMap f.range.val.toLinearMap z)) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        rw [relShear_tmul, map_mul, coact_val_rangeComodule, TensorProduct.map_tmul]
        exact (relShear_tmul _ _ _ _).symm
    refine h1 (q.symm.injective (V.isTorsor.bijective_relShear.1 ?_))
    rw [← h2, ← h2, hxy]
  · obtain ⟨y, rfl⟩ : ∃ y, rangeTensor π f y = z :=
      TensorProduct.map_surjective f.rangeRestrict_surjective hπ z
    obtain ⟨w, rfl⟩ := T.isTorsor.bijective_relShear.2 y
    refine ⟨TensorProduct.map f.rangeRestrict.toLinearMap f.rangeRestrict.toLinearMap w, ?_⟩
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      refine hj ?_
      rw [TensorProduct.map_tmul, relShear_tmul, relShear_tmul, map_mul, map_mul, map_mul,
        coact_val_rangeComodule, rangeInclusion_rangeTensor hf]
      refine congrArg (· * _) ?_
      simp [rangeInclusion, rangeTensor]

end Range

variable {d : Derivation k S S} {δ : Derivation k T.A T.A}

/-- A derivation descends along a surjective map of torsors along a map of groups. -/
theorem exists_isConnectionOver_of_surjective {Q : AffineTorsor k H' S}
    (hδ : T.IsConnectionOver d δ) (w : HomAlong π (AlgHom.id k S) T Q)
    (hw : Function.Surjective w.toAlgHom) (h : ∀ a, w.toAlgHom a = 0 → w.toAlgHom (δ a) = 0) :
    ∃ δ' : Derivation k Q.A Q.A, Q.IsConnectionOver d δ' ∧
      ∀ a, w.toAlgHom (δ a) = δ' (w.toAlgHom a) := by
  have h1 := Derivation.liftOfSurjective_apply hw h
  refine ⟨Derivation.liftOfSurjective hw h, ⟨LinearMap.ext fun x => ?_, fun s => ?_⟩,
    fun a => (h1 a).symm⟩
  · obtain ⟨a, rfl⟩ := hw x
    have h2 : ∀ z : T.A ⊗[k] H, (Derivation.liftOfSurjective hw h).toLinearMap.rTensor H'
        (Algebra.TensorProduct.map w.toAlgHom (π : H →ₐ[k] H') z) =
          Algebra.TensorProduct.map w.toAlgHom (π : H →ₐ[k] H') (δ.toLinearMap.rTensor H z) :=
      fun z => by
        induction z with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x y => exact congrArg (· ⊗ₜ[k] π y) (h1 x)
    refine ((congrArg _ (w.coact_apply a)).trans (h2 _)).trans ?_
    rw [hδ.isEquivariant.apply]
    exact (w.coact_apply _).symm.trans (congrArg _ (h1 a).symm)
  · have h2 := h1 (algebraMap S T.A s)
    rw [w.map_algebraMap, hδ.apply_algebraMap, w.map_algebraMap] at h2
    exact h2

/-- **The closure of a reduction of the generic torsor** is a reduction if the rational functions on
the base that are functions on it are regular. -/
theorem exists_reduction_of_forall_exists [IsDedekindDomain S] [Algebra S E] [IsScalarTower k S E]
    [IsFractionRing S E] (hπ : Function.Surjective π)
    (u : HomAlong π (IsScalarTower.toAlgHom k S E) T V)
    (hu : ∀ a e, u.toAlgHom a = algebraMap E V.A e → ∃ s, algebraMap S E s = e) :
    ∃ (Q : AffineTorsor k H' S) (w : HomAlong π (AlgHom.id k S) T Q)
      (j : AffineTorsor.Hom (IsScalarTower.toAlgHom k S E) Q V),
      Function.Surjective w.toAlgHom ∧ Function.Injective j.toAlgHom ∧
        ∀ a, j.toAlgHom (w.toAlgHom a) = u.toAlgHom a := by
  let _ : Algebra S V.A := ((algebraMap E V.A).comp (algebraMap S E)).toAlgebra
  have : IsScalarTower S E V.A := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k S V.A := .of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S E V.A, ← IsScalarTower.algebraMap_apply k S E,
      ← IsScalarTower.algebraMap_apply]
  let f : T.A →ₐ[S] V.A := { u.toAlgHom.toRingHom with commutes' := u.map_algebraMap }
  have hf : ∀ a, V.coaction.coact (f a) =
    Algebra.TensorProduct.map (f.restrictScalars k) (π : H →ₐ[k] H') (T.coaction.coact a) :=
    u.coact_apply
  let Q : AffineTorsor k H' S :=
    { A := f.range
      coaction := rangeComodule hf
      isAlgebraCoaction := isAlgebraCoaction_rangeComodule hf
      isTorsor := isTorsor_range hf hu hπ }
  let w : HomAlong π (AlgHom.id k S) T Q :=
    { toAlgHom := f.rangeRestrict.restrictScalars k
      coact_apply := fun a => injective_rangeInclusion f ((coact_val_rangeComodule hf _).trans
        (rangeInclusion_rangeTensor hf a).symm)
      map_algebraMap := fun s => f.rangeRestrict.commutes s }
  let j : AffineTorsor.Hom (IsScalarTower.toAlgHom k S E) Q V :=
    { toAlgHom := f.range.val.restrictScalars k
      isEquivariant := V.isAlgebraCoaction.isEquivariant_val _ (isStable_range hf)
      map_algebraMap := fun s => rfl }
  exact ⟨Q, w, j, f.rangeRestrict_surjective, Subtype.val_injective, fun a => rfl⟩

/-- **Horizontal reductions of the generic torsor extend** to the curve. -/
theorem exists_reduction_of_homAlong [Algebra.FiniteType k H] [IsDedekindDomain S] [Algebra S E]
    [IsScalarTower k S E] [IsFractionRing S E] (hπ : Function.Surjective π)
    (hd : ∀ I : Ideal S, I ≠ ⊥ → (∀ a ∈ I, d a ∈ I) → I = ⊤) (hδ : T.IsConnectionOver d δ)
    (u : HomAlong π (IsScalarTower.toAlgHom k S E) T V)
    (hu : ∀ a, u.toAlgHom a = 0 → u.toAlgHom (δ a) = 0) :
    ∃ (Q : AffineTorsor k H' S) (w : HomAlong π (AlgHom.id k S) T Q)
      (j : AffineTorsor.Hom (IsScalarTower.toAlgHom k S E) Q V) (δ' : Derivation k Q.A Q.A),
      Function.Surjective w.toAlgHom ∧ Function.Injective j.toAlgHom ∧
        (∀ a, j.toAlgHom (w.toAlgHom a) = u.toAlgHom a) ∧ Q.IsConnectionOver d δ' ∧
          ∀ a, w.toAlgHom (δ a) = δ' (w.toAlgHom a) := by
  obtain ⟨Q, w, j, hw, hj, hjw⟩ := exists_reduction_of_forall_exists hπ u fun a e hae =>
    exists_algebraMap_eq_of_homAlong hd hδ u hu hae
  obtain ⟨δ', hδ', h⟩ := exists_isConnectionOver_of_surjective hδ w hw fun a ha => hj <| by
    rw [hjw, hu a (by rw [← hjw, ha, map_zero]), map_zero]
  exact ⟨Q, w, j, δ', hw, hj, hjw, hδ', h⟩

end MainEquivalence
