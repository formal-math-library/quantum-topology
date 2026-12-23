import Canon.NumberTheory.ClassFieldTheory.IdeleNorm

noncomputable section

open IsDedekindDomain HeightOneSpectrum NumberField

namespace NumberField.GaloisActionAbove

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*} {Kv : Type*} {Lw : ι → Type*}
  [Field Kv] [∀ w, Field (Lw w)] [∀ w, TopologicalSpace (Lw w)] {i : ∀ w, L →+* Lw w}
  {j : ∀ w, Kv →+* Lw w}

/-- Every `σ` fixes the diagonal image `(i_w k)_w` of an element `k ∈ K`.
Catalogue: nt-con-galois-action-on-the-product-of-completions-above-a-prime. -/
theorem map_diag_algebraMap (S : GaloisActionAbove K L Kv Lw i j) (σ : Gal(L/K)) (k : K) :
    S.toHom σ (fun w => i w (algebraMap K L k)) = fun w => i w (algebraMap K L k) := by
  rw [S.map_diag, σ.commutes]

/-- The action is a left action compatible with `L`: `σ (τ (i_w a)_w) = (i_w (σ (τ a)))_w`.
Catalogue: nt-con-galois-action-on-the-product-of-completions-above-a-prime. -/
theorem map_map_diag (S : GaloisActionAbove K L Kv Lw i j) (σ τ : Gal(L/K)) (a : L) :
    S.toHom σ (S.toHom τ fun w => i w a) = fun w => i w (σ (τ a)) := by
  rw [S.map_diag, S.map_diag]

/-- Non-instance: with at least one place above `v`, a nontrivial `σ` does not act trivially on
`∏_{w|v} L_w`.
Catalogue: nt-con-galois-action-on-the-product-of-completions-above-a-prime. -/
theorem toHom_ne_one [Nonempty ι] (S : GaloisActionAbove K L Kv Lw i j) {σ : Gal(L/K)}
    (hσ : σ ≠ 1) : S.toHom σ ≠ 1 := by
  intro h
  apply hσ
  ext a
  have h1 := congrFun (S.map_diag σ a) (Classical.arbitrary ι)
  rw [h, RingAut.one_apply] at h1
  exact ((i _).injective h1).symm

omit [Algebra K L] in
/-- Degenerate case `L = K`: the trivial action of `Gal(K/K)` on `∏_w L_w` is an instance.
Catalogue: nt-con-galois-action-on-the-product-of-completions-above-a-prime. -/
theorem exists_toHom_eq_one_self {i : ∀ w, K →+* Lw w} :
    ∃ S : GaloisActionAbove K K Kv Lw i j, S.toHom = 1 :=
  ⟨{ toHom := 1
     continuous := fun _ => continuous_id
     map_const := fun _ _ => rfl
     map_diag := fun σ a => funext fun _ => congrArg (i _) (σ.commutes a).symm }, rfl⟩

end NumberField.GaloisActionAbove

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace IsDedekindDomain.HeightOneSpectrum

/-- `K_v → L_w` extends `K → L`: it sends `k ∈ K ⊆ K_v` to `k ∈ L ⊆ L_w`.
Catalogue: nt-con-norm-map-on-ideles. -/
theorem adicCompletionMap_coe (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] (k : K) :
    adicCompletionMap v w (k : v.adicCompletion K) = (algebraMap K L k : w.adicCompletion L) := by
  simp only [adicCompletionMap, RingHom.coe_comp, Function.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, adicCompletion.equiv_apply]
  rw [UniformSpace.Completion.mapRingHom_coe]
  rfl

/-- `K_v → L_w` is continuous.
Catalogue: nt-con-norm-map-on-ideles. -/
theorem continuous_adicCompletionMap (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] : Continuous (adicCompletionMap v w) :=
  (adicCompletion.continuous_ofCompletion (K := L) (v := w)).comp <|
    UniformSpace.Completion.continuous_map.comp
      (adicCompletion.continuous_toCompletion (K := K) (v := v))

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField.IdeleGroup

/-- At a finite `v`, an idèle whose components above `v` are all `c ∈ K_v` has local norm
`∏_{w|v} c^{[L_w:K_v]}`.
Catalogue: nt-con-norm-map-on-ideles. -/
theorem localNorm_finite_const (v : HeightOneSpectrum (𝓞 K)) (a : IdeleGroup L)
    (c : v.adicCompletion K)
    (h : ∀ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
      (a.2.1 w.1 : w.1.adicCompletion L) = letI := w.2; adicCompletionMap v w.1 c) :
    ((localNorm K L a).2 v : v.adicCompletion K) =
      ∏ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
        c ^ (letI := w.2; letI := (adicCompletionMap v w.1).toAlgebra;
          Module.finrank (v.adicCompletion K) (w.1.adicCompletion L)) := by
  have e : (localNorm K L a).2 v =
      (∏ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
        letI := w.2
        letI := (adicCompletionMap v w.1).toAlgebra
        (Units.map (Algebra.norm (v.adicCompletion K))).comp
          ((RestrictedProduct.evalMonoidHom
            (fun w : HeightOneSpectrum (𝓞 L) => (w.adicCompletion L)ˣ) w.1).comp
            (MonoidHom.snd (Π w : InfinitePlace L, (w.Completion)ˣ) (FiniteIdeleGroup L)))) a :=
    rfl
  rw [e]
  refine (congrArg Units.val (MonoidHom.finsetProd_apply _ _ _)).trans ?_
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  exact letI := w.2; letI := (adicCompletionMap v w.1).toAlgebra
    (congrArg (Algebra.norm (v.adicCompletion K)) (h w)).trans (Algebra.norm_algebraMap c)

/-- At an infinite `v`, an idèle whose components above `v` are all `c ∈ K_v` has local norm
`∏_{w|v} c^{[L_w:K_v]}`.
Catalogue: nt-con-norm-map-on-ideles. -/
theorem localNorm_infinite_const (v : InfinitePlace K) (a : IdeleGroup L) (c : v.Completion)
    (h : ∀ w : {w : InfinitePlace L // w.LiesOver v},
      (a.1 w.1 : w.1.Completion) = letI := w.2; LiesOver.completionMap (v := v) (w := w.1) c) :
    ((localNorm K L a).1 v : v.Completion) =
      ∏ w : {w : InfinitePlace L // w.LiesOver v},
        c ^ (letI := w.2; letI := (LiesOver.completionMap (v := v) (w := w.1)).toAlgebra;
          Module.finrank v.Completion w.1.Completion) := by
  have e : (localNorm K L a).1 v =
      (∏ w : {w : InfinitePlace L // w.LiesOver v},
        letI := w.2
        letI := (LiesOver.completionMap (v := v) (w := w.1)).toAlgebra
        (Units.map (Algebra.norm v.Completion)).comp
          ((Pi.evalMonoidHom (fun w : InfinitePlace L => (w.Completion)ˣ) w.1).comp
            (MonoidHom.fst (Π w : InfinitePlace L, (w.Completion)ˣ) (FiniteIdeleGroup L)))) a :=
    rfl
  rw [e]
  refine (congrArg Units.val (MonoidHom.finsetProd_apply _ _ _)).trans ?_
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  exact letI := w.2; letI := (LiesOver.completionMap (v := v) (w := w.1)).toAlgebra
    (congrArg (Algebra.norm v.Completion) (h w)).trans (Algebra.norm_algebraMap c)

/-- `Nm_{L/K} : I_L → I_K` is unique: its components are determined.
Catalogue: nt-con-norm-map-on-ideles. -/
theorem NormMap.subsingleton : Subsingleton (NormMap K L) := by
  refine ⟨fun N N' => ?_⟩
  rcases N with ⟨f, hf₁, hf₂, hf₃⟩
  rcases N' with ⟨g, hg₁, hg₂, hg₃⟩
  obtain rfl : f = g := MonoidHom.ext fun a => Prod.ext
    (funext fun v => (hf₁ a v).trans (hg₁ a v).symm)
    (Subtype.ext (funext fun v => (hf₂ a v).trans (hg₂ a v).symm))
  rfl

/-- ANT 8.3 at infinite places, from the laws of `Nm`: `∏_{w|v} Nm_{L_w/K_v}(x) = Nm_{L/K}(x)` in
`K_v` for `x ∈ L^×`.
Catalogue: nt-con-norm-map-on-ideles. -/
theorem NormMap.localNorm_principal (N : NormMap K L) (x : Lˣ) (v : InfinitePlace K) :
    (localNorm K L (principal L x)).1 v =
      Units.map (algebraMap K v.Completion) (Units.map (Algebra.norm K : L →* K) x) := by
  rw [← N.infinite_apply, N.map_principal]
  rfl

/-- Degenerate case `L = K`: a norm map `I_K → I_K` exists, and it is the identity.
Catalogue: nt-con-norm-map-on-ideles. -/
theorem NormMap.exists_toHom_eq_id_self : ∃ N : NormMap K K, N.toHom = MonoidHom.id _ := by
  have norm_id {F : Type _} [Field F] (f : F →+* F) (hf : f = RingHom.id F) (x : F) :
      (letI := f.toAlgebra; Algebra.norm F x) = x := by
    subst hf
    exact congrFun (congrArg DFunLike.coe (Algebra.norm_self F)) x
  refine ⟨⟨MonoidHom.id _, fun a v => ?_, fun a v => ?_, fun x => ?_⟩, rfl⟩
  · symm
    have hv : v.LiesOver v := ⟨rfl⟩
    have : Subsingleton {w : InfinitePlace K // w.LiesOver v} := ⟨fun w w' => Subtype.ext <|
      (haveI := w.2; InfinitePlace.LiesOver.comap_eq w.1 v).trans
        (haveI := w'.2; InfinitePlace.LiesOver.comap_eq w'.1 v).symm⟩
    have e : (localNorm K K a).1 v =
        (∏ w : {w : InfinitePlace K // w.LiesOver v},
          letI := w.2
          letI := (LiesOver.completionMap (v := v) (w := w.1)).toAlgebra
          (Units.map (Algebra.norm v.Completion)).comp
            ((Pi.evalMonoidHom (fun w : InfinitePlace K => (w.Completion)ˣ) w.1).comp
              (MonoidHom.fst (Π w : InfinitePlace K, (w.Completion)ˣ) (FiniteIdeleGroup K)))) a :=
      rfl
    rw [e]
    refine (MonoidHom.finsetProd_apply _ _ _).trans ?_
    rw [Fintype.prod_subsingleton _ ⟨v, hv⟩]
    refine Units.ext (norm_id _ (RingHom.ext fun x => congrFun
      ((InfinitePlace.Completion.denseRange_coe v).equalizer LiesOver.continuous_completionMap
        continuous_id (funext fun y => ?_)) x) _)
    simp only [Function.comp_apply, id]
    rw [LiesOver.completionMap_coe]
    rfl
  · symm
    have hv : @Ideal.LiesOver (𝓞 K) _ (𝓞 K) _ (inst_ringOfIntegersAlgebra K K) v.asIdeal
        v.asIdeal := ⟨(Ideal.comap_id _).symm⟩
    refine (MonoidHom.finsetProd_apply _ _ _).trans ?_
    refine (@Fintype.prod_subsingleton _ _ _ _ ⟨fun w w' => Subtype.ext <|
      (HeightOneSpectrum.ext (w.2.over.symm.trans (Ideal.comap_id _))).trans
        (HeightOneSpectrum.ext (w'.2.over.symm.trans (Ideal.comap_id _))).symm⟩ _
      ⟨v, hv⟩).trans ?_
    refine Units.ext (norm_id _ ?_ _)
    refine RingHom.ext fun x => congrFun ((denseRange_algebraMap (K := K) (v := v)).equalizer
      (continuous_adicCompletionMap v v) continuous_id (funext fun y => ?_)) x
    exact adicCompletionMap_coe v v y
  · refine congrArg (principal K) (Units.ext ?_)
    exact (congrFun (congrArg DFunLike.coe (Algebra.norm_self K)) _).symm

/-- `Nm_{L/K} : C_L → C_K` sends the class of `a` to the class of `Nm_{L/K}(a)`.
Catalogue: nt-con-the-norm-map-on-idele-classes. -/
theorem NormMap.classNorm_mk (N : NormMap K L) (a : IdeleGroup L) :
    N.classNorm (QuotientGroup.mk a) = QuotientGroup.mk (N.toHom a) :=
  rfl

/-- Changing the representative by `x ∈ L^×` does not change the class of the norm:
`Nm(a · x) ≡ Nm(a) mod K^×`.
Catalogue: nt-con-the-norm-map-on-idele-classes. -/
theorem NormMap.classNorm_mk_mul_principal (N : NormMap K L) (a : IdeleGroup L) (x : Lˣ) :
    N.classNorm (QuotientGroup.mk (a * principal L x)) = QuotientGroup.mk (N.toHom a) := by
  show (QuotientGroup.mk (N.toHom (a * principal L x)) : IdeleGroup K ⧸ (principal K).range) = _
  rw [map_mul, N.map_principal, QuotientGroup.mk_mul]
  rw [(QuotientGroup.eq_one_iff _).2 (MonoidHom.mem_range.2 ⟨_, rfl⟩), mul_one]

/-- The kernel of `Nm_{L/K} : C_L → C_K`: the class of `a` goes to `1` exactly when
`Nm_{L/K}(a) ∈ K^×`.
Catalogue: nt-con-the-norm-map-on-idele-classes. -/
theorem NormMap.classNorm_mk_eq_one_iff (N : NormMap K L) (a : IdeleGroup L) :
    N.classNorm (QuotientGroup.mk a) = 1 ↔ N.toHom a ∈ (principal K).range :=
  QuotientGroup.eq_one_iff _

/-- Degenerate case `L = K`: `Nm_{K/K} : C_K → C_K` is the identity.
Catalogue: nt-con-the-norm-map-on-idele-classes. -/
theorem NormMap.classNorm_self (N : NormMap K K) : N.classNorm = MonoidHom.id _ := by
  have norm_id {F : Type _} [Field F] (f : F →+* F) (hf : f = RingHom.id F) (x : F) :
      (letI := f.toAlgebra; Algebra.norm F x) = x := by
    subst hf
    exact congrFun (congrArg DFunLike.coe (Algebra.norm_self F)) x
  have hN : N.toHom = MonoidHom.id _ := by
    refine MonoidHom.ext fun a => Prod.ext (funext fun v => ?_)
      (Subtype.ext (funext fun v => ?_))
    · rw [N.infinite_apply]
      have hv : v.LiesOver v := ⟨rfl⟩
      have : Subsingleton {w : InfinitePlace K // w.LiesOver v} := ⟨fun w w' => Subtype.ext <|
        (haveI := w.2; InfinitePlace.LiesOver.comap_eq w.1 v).trans
          (haveI := w'.2; InfinitePlace.LiesOver.comap_eq w'.1 v).symm⟩
      have e : (localNorm K K a).1 v =
          (∏ w : {w : InfinitePlace K // w.LiesOver v},
            letI := w.2
            letI := (LiesOver.completionMap (v := v) (w := w.1)).toAlgebra
            (Units.map (Algebra.norm v.Completion)).comp
              ((Pi.evalMonoidHom (fun w : InfinitePlace K => (w.Completion)ˣ) w.1).comp
                (MonoidHom.fst (Π w : InfinitePlace K, (w.Completion)ˣ) (FiniteIdeleGroup K)))) a :=
        rfl
      rw [e]
      refine (MonoidHom.finsetProd_apply _ _ _).trans ?_
      rw [Fintype.prod_subsingleton _ ⟨v, hv⟩]
      refine Units.ext (norm_id _ (RingHom.ext fun x => congrFun
        ((InfinitePlace.Completion.denseRange_coe v).equalizer LiesOver.continuous_completionMap
          continuous_id (funext fun y => ?_)) x) _)
      simp only [Function.comp_apply, id]
      rw [LiesOver.completionMap_coe]
      rfl
    · rw [N.finite_apply]
      have hv : @Ideal.LiesOver (𝓞 K) _ (𝓞 K) _ (inst_ringOfIntegersAlgebra K K) v.asIdeal
          v.asIdeal := ⟨(Ideal.comap_id _).symm⟩
      refine (MonoidHom.finsetProd_apply _ _ _).trans ?_
      refine (@Fintype.prod_subsingleton _ _ _ _ ⟨fun w w' => Subtype.ext <|
        (HeightOneSpectrum.ext (w.2.over.symm.trans (Ideal.comap_id _))).trans
          (HeightOneSpectrum.ext (w'.2.over.symm.trans (Ideal.comap_id _))).symm⟩ _
        ⟨v, hv⟩).trans ?_
      refine Units.ext (norm_id _ ?_ _)
      refine RingHom.ext fun x => congrFun ((denseRange_algebraMap (K := K) (v := v)).equalizer
        (continuous_adicCompletionMap v v) continuous_id (funext fun y => ?_)) x
      exact adicCompletionMap_coe v v y
  refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun a => ?_)
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, NormMap.classNorm_mk, hN,
    MonoidHom.id_apply]

/-- The components of `σ α` above a finite `v` depend only on the components of `α` above `v`.
Catalogue: nt-con-galois-action-on-the-id-le-group-i-l. -/
theorem GaloisAction.finite_local (A : GaloisAction K L) (σ : Gal(L/K)) (a b : IdeleGroup L)
    (v : HeightOneSpectrum (𝓞 K))
    (hab : ∀ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
      a.2.1 w.1 = b.2.1 w.1)
    (w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}) :
    (A.toHom σ a).2.1 w.1 = (A.toHom σ b).2.1 w.1 := by
  have e : (fun w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} =>
      (a.2.1 w.1 : w.1.adicCompletion L)) =
      fun w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} =>
        (b.2.1 w.1 : w.1.adicCompletion L) :=
    funext fun w => congrArg Units.val (hab w)
  exact Units.ext (congrFun ((A.finite_apply σ a v).trans
    ((congrArg (fun x => (A.aboveFinite v).toHom σ x) e).trans (A.finite_apply σ b v).symm)) w)

/-- `σ i_L(x) = i_L(σ x)` at every infinite `w | v`: the `w`-component of `σ` applied to the
principal idèle of `x ∈ L^×` is `σ x ∈ L ⊆ L_w`.
Catalogue: nt-con-galois-action-on-the-id-le-group-i-l. -/
theorem GaloisAction.principal_infinite (A : GaloisAction K L) (σ : Gal(L/K)) (x : Lˣ)
    (v : InfinitePlace K) (w : {w : InfinitePlace L // w.LiesOver v}) :
    ((A.toHom σ (principal L x)).1 w.1 : w.1.Completion) = algebraMap L w.1.Completion (σ x) :=
  congrFun ((A.infinite_apply σ (principal L x) v).trans ((A.aboveInfinite v).map_diag σ x)) w

/-- The principal embedding `L^× → I_L` is `G`-equivariant: `σ i_L(x) = i_L(σ x)` at every
finite and every infinite place.
Catalogue: nt-con-galois-action-on-the-id-le-group-i-l. -/
theorem GaloisAction.map_principal (A : GaloisAction K L) (σ : Gal(L/K)) (x : Lˣ) :
    A.toHom σ (principal L x) = principal L (Units.map (σ : L →* L) x) := by
  refine Prod.ext (funext fun w => Units.ext ?_) (Subtype.ext (funext fun w => Units.ext ?_))
  · have hw : w.LiesOver (w.comap (algebraMap K L)) := ⟨rfl⟩
    exact A.principal_infinite σ x _ ⟨w, hw⟩
  · let v : HeightOneSpectrum (𝓞 K) := w.under (𝓞 K)
    have hw : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    exact congrFun ((A.finite_apply σ (principal L x) v).trans
      ((A.aboveFinite v).map_diag σ x)) ⟨w, hw⟩

/-- Non-instance: the action is faithful, a nontrivial `σ` does not act trivially on `I_L`.
Catalogue: nt-con-galois-action-on-the-id-le-group-i-l. -/
theorem GaloisAction.toHom_ne_one (A : GaloisAction K L) {σ : Gal(L/K)} (hσ : σ ≠ 1) :
    A.toHom σ ≠ 1 := by
  intro h
  apply hσ
  ext a
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero]
  have h1 := A.map_principal σ (Units.mk0 a ha)
  rw [h, MulAut.one_apply] at h1
  let w : InfinitePlace L := Classical.arbitrary _
  have h2 := congrArg (fun b : IdeleGroup L => ((b.1 w : w.Completionˣ) : w.Completion)) h1
  exact ((algebraMap L w.Completion).injective h2).symm

/-- For `L = K`, every `σ ∈ Gal(K/K)` acts trivially on `I_K` (true of any hom out of the trivial
group).
Catalogue: nt-con-galois-action-on-the-id-le-group-i-l. -/
theorem GaloisAction.toHom_self_eq_one (A : GaloisAction K K) (σ : Gal(K/K)) :
    A.toHom σ = 1 := by
  rw [Subsingleton.elim σ 1, map_one]

/-- Degenerate case `L = K`: the trivial action of `Gal(K/K)` on `I_K`, with trivial local actions
at every place, is a Galois action on the idèles.
Catalogue: nt-con-galois-action-on-the-id-le-group-i-l. -/
theorem GaloisAction.exists_toHom_eq_one_self : ∃ A : GaloisAction K K, A.toHom = 1 :=
  ⟨{ toHom := 1
     aboveInfinite := fun _ =>
       { toHom := 1
         continuous := fun _ => continuous_id
         map_const := fun _ _ => rfl
         map_diag := fun σ a => funext fun _ =>
           congrArg (fun x => algebraMap K _ x) (σ.commutes a).symm }
     aboveFinite := fun _ =>
       { toHom := 1
         continuous := fun _ => continuous_id
         map_const := fun _ _ => rfl
         map_diag := fun σ a => funext fun _ =>
           congrArg (fun x => algebraMap K _ x) (σ.commutes a).symm }
     infinite_apply := fun _ _ _ => rfl
     finite_apply := fun _ _ _ => rfl }, rfl⟩

end NumberField.IdeleGroup

end
