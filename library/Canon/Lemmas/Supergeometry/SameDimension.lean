import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FurtherTheory.StolzTeichner.SameDimension
import Canon.Lemmas.Supergeometry.DomainHom
import Canon.Lemmas.Supergeometry.Embedding
import Canon.Lemmas.Supergeometry.FromDomain
import Canon.Lemmas.Supergeometry.ReducedManifold

/-!
# Embeddings of real supermanifolds of the same dimension

## Main results

* `Supermanifold.Hom.IsEmbedding.cancel`: embeddings are monomorphisms.
* `Supermanifold.Hom.IsEmbedding.isOpenEmbeddingOn`: an embedding of supermanifolds of the same
  dimension is an open embedding.
-/

open TopologicalSpace Set Submodule

noncomputable section

namespace Supermanifold

variable {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}

/-- The value of a function on a superdomain at a point. -/
def bodyAt (v : V) : grassmannFunctions p q V →ₐ[ℝ] ℝ :=
  ExteriorAlgebra.algebraMapInv.comp ((Pi.evalAlgHom ℝ _ v).comp (Subalgebra.val _))

/-- The coordinates of a superdomain that vanish at a point. -/
def coordinateAt (v : V) : Fin p ⊕ Fin q → grassmannFunctions p q V :=
  Sum.elim (fun i => ofSmooth q (coordinate i - algebraMap ℝ _ (v.1 i)))
    fun j => ofGrassmann V (ExteriorAlgebra.ι ℝ (Pi.single j 1))

theorem bodyAt_coordinateAt (v : V) (i : Fin p ⊕ Fin q) : bodyAt v (coordinateAt v i) = 0 := by
  rcases i with i | j
  · change ExteriorAlgebra.algebraMapInv (M := Fin q → ℝ) (algebraMap ℝ _ (v.1 i - v.1 i)) = 0
    rw [sub_self, map_zero, map_zero]
  · change ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℝ (Pi.single j 1)) = 0
    simp [ExteriorAlgebra.algebraMapInv]

/-- Up to products of two functions that vanish at a point, each function is a combination of the
coordinates. -/
theorem exists_sub_sum_mem (v : V) (a : grassmannFunctions p q V) : ∃ c : Fin p ⊕ Fin q → ℝ,
    a - algebraMap ℝ _ (bodyAt v a) - ∑ i, c i • coordinateAt v i ∈
      LinearMap.ker (bodyAt (q := q) v).toLinearMap ^ 2 := by
  set I := LinearMap.ker (bodyAt (q := q) v).toLinearMap
  have hI (a) : a - algebraMap ℝ _ (bodyAt v a) ∈ I :=
    LinearMap.mem_ker.2 (by simp)
  let T : Subalgebra ℝ (grassmannFunctions p q V) :=
    { carrier := {a | ∃ c : Fin p ⊕ Fin q → ℝ,
        a - algebraMap ℝ _ (bodyAt v a) - ∑ i, c i • coordinateAt v i ∈ I ^ 2}
      mul_mem' := by
        rintro a b ⟨c, hc⟩ ⟨d, hd⟩
        have h2 : (a - algebraMap ℝ _ (bodyAt v a)) * (b - algebraMap ℝ _ (bodyAt v b)) ∈ I ^ 2 :=
          pow_two I ▸ Submodule.mul_mem_mul (hI a) (hI b)
        refine ⟨bodyAt v a • d + bodyAt v b • c, ?_⟩
        convert add_mem (add_mem (smul_mem _ (bodyAt v a) hd) (smul_mem _ (bodyAt v b) hc)) h2
          using 1
        simp only [Pi.add_apply, Pi.smul_apply, add_smul, smul_eq_mul, mul_smul,
          Finset.sum_add_distrib, ← Finset.smul_sum, Algebra.algebraMap_eq_smul_one, smul_sub,
          sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_mul]
        rw [smul_comm (bodyAt v b) (bodyAt v a)]
        abel
      add_mem' := by
        rintro a b ⟨c, hc⟩ ⟨d, hd⟩
        refine ⟨c + d, ?_⟩
        convert add_mem hc hd using 1
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
        abel
      algebraMap_mem' := fun z => ⟨0, by simp [AlgHom.commutes]⟩ }
  have hT (i) (b : grassmannFunctions p q V) : coordinateAt v i * b ∈ T := by
    refine ⟨bodyAt v b • Pi.single i 1, ?_⟩
    have h := Submodule.mul_mem_mul (show coordinateAt v i ∈ I from bodyAt_coordinateAt v i) (hI b)
    convert (pow_two I).ge h using 1
    rw [map_mul, bodyAt_coordinateAt, zero_mul, map_zero, sub_zero, Finset.sum_eq_single i]
    · simp [mul_sub, Algebra.algebraMap_eq_smul_one]
    · intro j _ hj
      simp [hj]
    · simp
  have hs (f : smoothFunctions V) : ofSmooth q f ∈ T := by
    obtain ⟨g, hg⟩ := exists_eq_add_sum f v
    rw [hg, map_add, AlgHom.commutes, map_sum]
    exact T.add_mem (T.algebraMap_mem _) (T.sum_mem fun i _ =>
      (map_mul (ofSmooth q) _ (g i)).symm ▸ hT (.inl i) _)
  have hg (w : ExteriorAlgebra ℝ (Fin q → ℝ)) : ofGrassmann V w ∈ T := by
    induction w using ExteriorAlgebra.induction with
    | algebraMap r => exact (AlgHom.commutes (ofGrassmann V) r).symm ▸ T.algebraMap_mem r
    | ι x =>
      rw [← (Pi.basisFun ℝ (Fin q)).sum_repr x, map_sum, map_sum]
      refine T.sum_mem fun j _ => ?_
      rw [map_smul, map_smul, Pi.basisFun_apply]
      exact T.smul_mem (mul_one (coordinateAt v (.inr j)) ▸ hT (.inr j) 1 :
        coordinateAt v (.inr j) ∈ T) _
    | mul a b ha hb => exact (map_mul (ofGrassmann V) a b).symm ▸ T.mul_mem ha hb
    | add a b ha hb => exact (map_add (ofGrassmann V) a b).symm ▸ T.add_mem ha hb
  obtain ⟨x, rfl⟩ := (tensorEquiv q V).surjective a
  induction x with
  | zero => exact (map_zero (tensorEquiv q V)).symm ▸ T.zero_mem
  | tmul f w => exact tensorEquiv_tmul (q := q) f w ▸ T.mul_mem (hs f) (hg w)
  | add x y hx hy => exact (map_add (tensorEquiv q V) x y).symm ▸ T.add_mem hx hy

/-- The derivatives of a function on a superdomain at a point. -/
def derivativeAt (v : V) : grassmannFunctions p q V →ₗ[ℝ] Fin p ⊕ Fin q → ℝ :=
  LinearMap.pi (Sum.elim
    (fun i => LinearMap.proj v ∘ₗ (smoothFunctions V).val.toLinearMap ∘ₗ partialDeriv i ∘ₗ
      applyForm ExteriorAlgebra.algebraMapInv.toLinearMap)
    fun j => LinearMap.proj j ∘ₗ ExteriorAlgebra.ιInv ∘ₗ LinearMap.proj v ∘ₗ
      (grassmannFunctions p q V).val.toLinearMap)

theorem derivativeAt_mul (v : V) {x y : grassmannFunctions p q V} (hx : bodyAt v x = 0)
    (hy : bodyAt v y = 0) : derivativeAt v (x * y) = 0 := by
  ext i
  rcases i with i | j
  · have e : applyForm ExteriorAlgebra.algebraMapInv.toLinearMap (x * y) =
        applyForm ExteriorAlgebra.algebraMapInv.toLinearMap x *
          applyForm ExteriorAlgebra.algebraMapInv.toLinearMap y :=
      Subtype.ext (funext fun _ => map_mul ExteriorAlgebra.algebraMapInv _ _)
    change (partialDeriv i (applyForm ExteriorAlgebra.algebraMapInv.toLinearMap (x * y))).1 v = 0
    rw [e, partialDeriv_mul]
    change _ * bodyAt v y + bodyAt v x * _ = 0
    rw [hx, hy, mul_zero, zero_mul, add_zero]
  · exact congrFun (FurtherTheory.ExteriorAlgebra.ιInv_mul hx hy) j

theorem derivativeAt_coordinateAt (v : V) (i : Fin p ⊕ Fin q) :
    derivativeAt v (coordinateAt v i) = Pi.single i 1 := by
  ext k
  rcases i with i | j
  · rcases k with k | k
    · have e (f : smoothFunctions V) :
          applyForm ExteriorAlgebra.algebraMapInv.toLinearMap (ofSmooth q f) = f :=
        Subtype.ext (funext fun _ => AlgHom.commutes ExteriorAlgebra.algebraMapInv _)
      change (partialDeriv k (applyForm _ (ofSmooth q _))).1 v = _
      rw [e, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, partialDeriv_one,
        partialDeriv_coordinate, smul_zero, sub_zero]
      rcases eq_or_ne k i with rfl | h
      · simp
      · simp [h]
    · change ExteriorAlgebra.ιInv (M := Fin q → ℝ) (algebraMap ℝ _ (v.1 i - v.1 i)) k = _
      simp
  · rcases k with k | k
    · have e : applyForm ExteriorAlgebra.algebraMapInv.toLinearMap
          (coordinateAt (q := q) v (.inr j)) = 0 :=
        Subtype.ext (funext fun _ => bodyAt_coordinateAt v (.inr j))
      change (partialDeriv k (applyForm _ _)).1 v = _
      rw [e, map_zero]
      simp
    · change ExteriorAlgebra.ιInv (ExteriorAlgebra.ι ℝ (Pi.single j 1)) k = _
      rw [ExteriorAlgebra.ι_leftInverse]
      rcases eq_or_ne k j with rfl | h
      · simp
      · simp [h]

/-- A function with an even or odd image can be replaced by one that is itself even or odd. -/
theorem exists_parity_eq {A : SuperCommAlgebra} {B : Type*} [AddCommGroup B] [Module ℝ B]
    {Φ : A →ₗ[ℝ] B} {ε : ℝ} (hε : ε * ε = 1) {a : A} {b : B} (ha : Φ a = b)
    (h : Φ (A.parity a) = ε • b) : ∃ a, A.parity a = ε • a ∧ Φ a = b := by
  refine ⟨(2⁻¹ : ℝ) • (a + ε • A.parity a), ?_, ?_⟩
  · rw [smul_comm ε, map_smul, map_add, map_smul, A.parity_parity, smul_add ε, smul_smul,
      hε, one_smul, add_comm]
  · rw [map_smul, map_add, map_smul, h, ha, smul_smul, hε, one_smul, ← two_smul ℝ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]

/-- A homomorphism of functions on superdomains of the same dimension is injective if its image
contains the coordinates. -/
theorem injective_of_coords {p' q' : ℕ} (hp : p' = p) (hq : q' = q)
    {W : Opens (EuclideanSpace ℝ (Fin p'))} {A : SuperCommAlgebra}
    {τ : A ≃ₐ[ℝ] grassmannFunctions p' q' W} {Φ : A →ₐ[ℝ] grassmannFunctions p q V}
    (hτ : ∀ a w, (τ (A.parity a)).1 w = CliffordAlgebra.involute ((τ a).1 w))
    (hΦ : ∀ a v, (Φ (A.parity a)).1 v = CliffordAlgebra.involute ((Φ a).1 v))
    (h : ∀ w : W, ∃ v : V, ∀ a, bodyAt v (Φ a) = bodyAt w (τ a))
    (hX : ∀ i, ∃ a, Φ a = ofSmooth q (coordinate i))
    (hΘ : ∀ j, ∃ a, Φ a = ofGrassmann V (ExteriorAlgebra.ι ℝ (Pi.single j 1))) :
    Function.Injective Φ := by
  subst hp hq
  choose b hb using h
  have key {ε : ℝ} (hε : ε * ε = 1) {f : grassmannFunctions p' q' V}
      (hf : ∀ v, CliffordAlgebra.involute (f.1 v) = ε • f.1 v) (h : ∃ a, Φ a = f) :
      ∃ a, (∀ w, CliffordAlgebra.involute ((τ a).1 w) = ε • (τ a).1 w) ∧ Φ a = f := by
    obtain ⟨a, ha⟩ := h
    obtain ⟨a, he, ha⟩ := exists_parity_eq (Φ := Φ.toLinearMap) hε ha
      (Subtype.ext (funext fun v => (hΦ a v).trans (ha ▸ hf v)))
    exact ⟨a, fun w => (hτ a w).symm.trans (congrArg (fun f => f.1 w)
      ((congrArg τ he).trans (map_smul τ ε a))), ha⟩
  choose X hX hX' using fun i => key (one_mul 1) (fun _ =>
    (AlgHom.commutes CliffordAlgebra.involute _).trans (one_smul ℝ _).symm) (hX i)
  choose Θ hΘ hΘ' using fun j => key (neg_mul_neg 1 1 |>.trans (one_mul 1)) (fun _ =>
    (CliffordAlgebra.involute_ι (Q := (0 : QuadraticForm ℝ (Fin q' → ℝ))) _).trans
      (neg_one_smul ℝ _).symm) (hΘ j)
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_algHom_coords (V := V) (X := fun i => τ (X i))
    (Θ := fun j => τ (Θ j)) (fun i w => (hX i w).trans (one_smul ℝ _))
    (fun j w => (hΘ j w).trans (neg_one_smul ℝ _)) b
    fun i w => (hb w _).symm.trans ((congrArg (bodyAt (b w)) (hX' i)).trans
      (AlgHom.commutes _ _))
  let Φ' : grassmannFunctions p' q' W →ₐ[ℝ] grassmannFunctions p' q' V := Φ.comp τ.symm.toAlgHom
  have hΦ' (a) : Φ' (τ a) = Φ a := congrArg Φ (τ.symm_apply_apply a)
  let ev {U : Opens (EuclideanSpace ℝ (Fin p'))} (u : U) :
      grassmannFunctions p' q' U →ₐ[ℝ] ExteriorAlgebra ℝ (Fin q' → ℝ) :=
    (Pi.evalAlgHom ℝ _ u).comp (Subalgebra.val _)
  have e (i) : Φ' (Ψ (ofSmooth q' (coordinate i))) = ofSmooth q' (coordinate i) :=
    (congrArg Φ' (hΨ i)).trans ((hΦ' _).trans (hX' i))
  have hs (a) : Φ' (Ψ a) = a := Subtype.ext (funext fun v => DFunLike.congr_fun
    (algHom_ext_coords (Ψ := (ev v).comp (Φ'.comp Ψ)) (Ψ' := ev v) v
      (fun i => (congrArg (bodyAt v) (e i)).trans (AlgHom.commutes _ _))
      (fun i => congrArg (ev v) (e i))
      fun j => congrArg (ev v) ((congrArg Φ' (hΨ' j)).trans ((hΦ' _).trans (hΘ' j)))) a)
  refine (injective_iff_map_eq_zero Φ).2 fun a ha => τ.injective ((Subtype.ext (funext fun w =>
    ?_)).trans (map_zero τ).symm)
  have h := FurtherTheory.mem_ker_pow_of_section (α := bodyAt w) (β := bodyAt (b w)) hs (fun f => by
      obtain ⟨a, rfl⟩ := τ.surjective f
      exact hΦ' a ▸ hb w a)
    (exists_sub_sum_mem w) (bodyAt_coordinateAt (b w)) (e := derivativeAt (b w))
    (fun _ _ => derivativeAt_mul (b w)) (derivativeAt_coordinateAt (b w))
    (Module.finrank ℝ (Fin q' → ℝ)) ((hΦ' a).trans ha)
  have h' := Submodule.mem_map_of_mem (f := (ev w).toLinearMap) h
  rw [Submodule.map_pow] at h'
  have hle : map (ev w).toLinearMap (LinearMap.ker (bodyAt w).toLinearMap) ≤
      LinearMap.ker ExteriorAlgebra.algebraMapInv.toLinearMap := by
    rintro _ ⟨a, ha, rfl⟩
    exact ha
  have h' := pow_le_pow_left' hle _ h'
  rwa [ExteriorAlgebra.ker_algebraMapInv_pow_eq_bot, Submodule.mem_bot] at h'

variable {M N : Supermanifold.{0}} {g : Hom N M}

/-- Morphisms to the source of an embedding are determined by their composites. -/
theorem Hom.IsEmbedding.cancel {T : Supermanifold.{0}} (hg : g.IsEmbedding) {h h' : Hom T N}
    (e : g.comp h = g.comp h') : h = h' := by
  refine Hom.ext_of_pullback (ContinuousMap.ext fun t =>
    hg.1.injective (congrArg (fun k : Hom T M => k t) e)) fun V b => eq_of_locally_eq fun t ht => ?_
  obtain ⟨W, hW, a, htW, ha⟩ := hg.2 V b (h t) ht
  refine ⟨Opens.comap (g.comp h).toContinuousMap W, fun s hs => hW hs, htW, ?_⟩
  have key (k : Hom T N) :
      (g.comp k).pullback W a = T.restrict (fun s hs => hW hs) (k.pullback V b) :=
    (congrArg (k.pullback _) ha).trans (k.pullback_restrict hW b)
  refine (key h).symm.trans ((Hom.pullback_congr e W a).trans ((congrArg _ (key h')).trans ?_))
  exact (T.restrict_restrict _ _ _).trans (T.restrict_restrict _ _ _).symm

/-- The value of a function at a point, in the trivialisation at another one. -/
theorem bodyAt_fromDomain (x : M.space) {U : Opens M.space} (a : M.functions U)
    {z : M.chartImage x} (hz : M.fromDomain x z ∈ U) :
    bodyAt (V := openImage (Opens.comap (M.fromDomain x).toContinuousMap U)) ⟨z.1, z, hz, rfl⟩
      ((M.fromDomain x).pullback U a) = M.evalAt ⟨M.fromDomain x z, hz⟩ a := by
  have h := M.algebraMapInv_chartEval a x (q := M.fromDomain x z) ((M.chartMap x).symm z).2 hz
  refine Eq.trans ?_ h
  have e : M.chartPoint x ((M.chartMap x).symm z).2 hz = ⟨z.1, z, hz, rfl⟩ :=
    Subtype.ext (congrArg (fun w : M.chartImage x => w.1) ((M.chartMap x).apply_symm_apply z))
  exact congrArg (fun w => ExteriorAlgebra.algebraMapInv (((M.fromDomain x).pullback U a).1 w))
    e.symm

/-- Finitely many functions are, near each point, the pullbacks of functions on one open set. -/
theorem Hom.IsEmbedding.exists_pullback_eq_of_finite (hg : g.IsEmbedding) {ι : Type*} [Finite ι]
    {V : Opens N.space} (b : ι → N.functions V) {x : N.space} (hx : x ∈ V) :
    ∃ (W : Opens M.space) (h : Opens.comap g.toContinuousMap W ≤ V), g x ∈ W ∧
      ∀ i, ∃ a, g.pullback W a = N.restrict h (b i) := by
  obtain ⟨W₀, h₀, -, hx₀, -⟩ := hg.2 V 1 x hx
  choose W h a hxW ha using fun i => hg.2 V (b i) x hx
  let W' : Opens M.space := ⟨⋂ i, W i, isOpen_iInter_of_finite fun i => (W i).2⟩
  have hW' (i) : W₀ ⊓ W' ≤ W i := fun y hy => mem_iInter.1 hy.2 i
  refine ⟨W₀ ⊓ W', fun y hy => h₀ hy.1, ⟨hx₀, mem_iInter.2 hxW⟩, fun i =>
    ⟨M.restrict (hW' i) (a i), ?_⟩⟩
  exact (g.pullback_restrict _ _).trans ((congrArg (N.restrict _) (ha i)).trans
    (N.restrict_restrict _ _ _))

/-- An embedding of supermanifolds of the same dimension is injective on the functions on its
image. -/
theorem Hom.IsEmbedding.injective_pullback (hg : g.IsEmbedding) (hp : M.evenDim = N.evenDim)
    (hq : M.oddDim = N.oddDim) {U : Opens M.space} (hU : (U : Set M.space) ⊆ range g) :
    Function.Injective (g.pullback U) := by
  refine (injective_iff_map_eq_zero (g.pullback U).toAlgHom).2 fun a ha =>
    eq_of_locally_eq fun y hy => ?_
  obtain ⟨x, rfl⟩ := hU hy
  let s := N.fromDomain x
  let t := M.fromDomain (g x)
  have hs := (N.isOpenEmbeddingOn_fromDomain x).bijective_pullback (N.range_fromDomain x).superset
  choose z hz using fun i => hs.2 (ofSmooth _ (coordinate i))
  choose ζ hζ using fun j => hs.2 (ofGrassmann _ (ExteriorAlgebra.ι ℝ (Pi.single j 1)))
  obtain ⟨W, hW, hxW, hc⟩ := hg.exists_pullback_eq_of_finite (Sum.elim z ζ) (N.mem_chartDomain x)
  let W' : Opens M.space := W ⊓ (U ⊓ M.chartDomain (g x))
  refine ⟨W', inf_le_right.trans inf_le_left, ⟨hxW, hy, M.mem_chartDomain (g x)⟩, ?_⟩
  have hV : Opens.comap g.toContinuousMap W' ≤ N.chartDomain x := fun _ hz => hW hz.1
  have hr {b f} (hb : s.pullback (N.chartDomain x) b = f)
      (h : ∃ a, g.pullback W a = N.restrict hW b) :
      ∃ a, s.pullback (Opens.comap g.toContinuousMap W') (g.pullback W' a) =
        (superDomain _ _ _).restrict (fun _ hz => hV hz) f := by
    obtain ⟨a, ha⟩ := h
    refine ⟨M.restrict inf_le_left a, ?_⟩
    rw [g.pullback_restrict, ha, N.restrict_restrict, s.pullback_restrict, hb]
  refine injective_of_coords hp hq (τ := AlgEquiv.ofBijective (t.pullback W').toAlgHom
      ((M.isOpenEmbeddingOn_fromDomain (g x)).bijective_pullback fun _ hz =>
        (M.range_fromDomain (g x)).superset hz.2.2))
    (Φ := (s.pullback (Opens.comap g.toContinuousMap W')).toAlgHom.comp (g.pullback W').toAlgHom)
    (fun a w => ?_) (fun a v => ?_) (fun w => ?_) (fun i => hr (hz i) (hc (.inl i)))
    (fun j => hr (hζ j) (hc (.inr j))) ?_
  · exact congrArg (fun b => b.1 w) ((t.pullback W').map_parity a)
  · exact congrArg (fun b => b.1 v) ((congrArg (s.pullback _) ((g.pullback W').map_parity a)).trans
      ((s.pullback _).map_parity _))
  · obtain ⟨_, z, hz, rfl⟩ := w
    obtain ⟨y, hy⟩ := hU hz.2.1
    have hyW : y ∈ Opens.comap g.toContinuousMap W' := (congrArg (· ∈ W') hy).mpr hz
    obtain ⟨w, rfl⟩ := (N.range_fromDomain x).superset (hV hyW)
    refine ⟨⟨w.1, w, hyW, rfl⟩, fun a => (bodyAt_fromDomain x _ hyW).trans
      ((evalAt_pullback g a ⟨_, hyW⟩).trans (Eq.trans ?_ (bodyAt_fromDomain (g x) a hz).symm))⟩
    exact congrArg (fun w : W' => M.evalAt w a) (Subtype.ext hy)
  · refine congrArg (s.pullback _) (((g.pullback_restrict _ a).trans ?_).trans
      (g.pullback_restrict _ 0).symm)
    exact congrArg (N.restrict _) (ha.trans (map_zero (g.pullback U).toAlgHom).symm)

/-- **An embedding of supermanifolds of the same dimension** is an open embedding. -/
theorem Hom.IsEmbedding.isOpenEmbeddingOn (hg : g.IsEmbedding) (hp : M.evenDim = N.evenDim)
    (hq : M.oddDim = N.oddDim) : g.IsOpenEmbeddingOn ⊤ := by
  let := N.chartedSpace
  let := M.chartedSpace
  have ho := Brouwer.isOpenMap_of_continuous_of_injective
    (E := EuclideanSpace ℝ (Fin N.evenDim)) (F := EuclideanSpace ℝ (Fin M.evenDim)) (by simp [hp])
    continuous_id Function.injective_id (fun x => ⟨chartAt _ x, mem_chart_source _ x⟩)
    (fun x => ⟨chartAt _ x, mem_chart_source _ x⟩) hg.1.continuous hg.1.injective
  refine isOpenEmbeddingOn_of_bijective ⟨hg.1, ho.isOpen_range⟩ fun V hV =>
    ⟨hg.injective_pullback hp hq hV, fun b => ?_⟩
  choose x hx using fun y : V => hV y.2
  have hxV (y : V) : x y ∈ Opens.comap g.toContinuousMap V := (congrArg (· ∈ V) (hx y)).mpr y.2
  choose W h a hxW ha using fun y => hg.2 _ b (x y) (hxV y)
  have hW (y : V) : y.1 ∈ W y := (congrArg (· ∈ W y) (hx y)).mp (hxW y)
  obtain ⟨c, hc, -⟩ := existsUnique_glue (W := fun y => W y ⊓ V) (U := V) (fun _ => inf_le_right)
    (fun y hy => ⟨⟨y, hy⟩, hW _, hy⟩) (fun y => M.restrict inf_le_left (a y)) fun y y' =>
      hg.injective_pullback hp hq (fun z (hz : z ∈ (W y ⊓ V) ⊓ (W y' ⊓ V)) => hV hz.1.2) (by
        simp only [g.pullback_restrict, ha, N.restrict_restrict])
  refine ⟨c, eq_of_locally_eq fun z hz => ⟨Opens.comap g.toContinuousMap (W ⟨g z, hz⟩ ⊓ V),
    fun _ hw => hw.2, ⟨hW ⟨g z, hz⟩, hz⟩, ?_⟩⟩
  refine (g.pullback_restrict inf_le_right c).symm.trans ((congrArg (g.pullback _) (hc _)).trans ?_)
  exact (g.pullback_restrict _ _).trans ((congrArg (N.restrict _) (ha _)).trans
    (N.restrict_restrict _ _ _))

end Supermanifold

end
