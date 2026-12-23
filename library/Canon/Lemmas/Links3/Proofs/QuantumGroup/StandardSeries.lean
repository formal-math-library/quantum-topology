import Canon.Lemmas.Links3.Proofs.QuantumGroup.StandardSeries.Canonical
import Canon.Lemmas.Links3.Proofs.QuantumGroup.StandardSeries.RootOfUnity
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiBraiding
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiBraidingHom

/-!
# Standard series and the quasi-R-matrix

`Canon.WeightRepresentation.IsStandardSeries` describes the series `∑ θ a b • (E_a ⊗ F_b)` in words
`a`, `b` that, with a Cartan part, gives the braiding of weight representations by the universal
R-matrix.  The official quasi-R-matrix `QuantumGroup.RestrictedUq.IsQuasiRMatrix` is a sum of
components `Θ_ν` in `U⁻ ⊗ U⁺` and gives the inverse of that braiding.  So the series is standard
exactly when it acts on tensor products as the inverse of the official quasi-R-matrix with its legs
exchanged.

## Main results

* `Published3.Links.StandardSeries.isStandardSeries_iff`: this equivalence, over every field and at
  every parameter that is no root of unity.
* `Published3.Links.StandardSeries.pow_ne_one_of_isStandardSeries`: at a root of unity there is no
  standard series, unless every `q_i` is `1` or `-1`.
-/

universe u v w

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup

noncomputable section

namespace Published3.Links.StandardSeries

open LusztigRep (flipAction IsLusztigBraidingInvAt)

section Series

variable {I : Type w} {D : Canon.CartanDatum I} {X : Type v} [AddCommGroup X]
  {R : Canon.RootDatum D X} {S : Type u} [CommRing S] {q : Sˣ}
  {U W U' W' : Canon.WeightRepresentation R q} {θ : List I → List I →₀ S}

/-- A homogeneous series gives the map that applies it, then the Cartan part and then the flip. -/
theorem isSeriesMap_iff (hinj : Function.Injective R.rootHom)
    (hθ : ∀ a, ∀ b ∈ (θ a).support, a.Perm b) {κ : X → X → Sˣ} {c : U.tensor W ⟶ W.tensor U} :
    Canon.WeightRepresentation.IsSeriesMap κ θ c ↔
      ∀ t, c.toLinearMap t =
        TensorProduct.comm S U.space W.space (U.cartanOperator W κ (U.seriesOperator W θ t)) := by
  obtain ⟨s, hs⟩ := U.exists_monomialE_support hinj
  have key : ∀ {x y : X} {v : U.space} {w : W.space}, v ∈ U.weightSpace x → w ∈ W.weightSpace y →
      TensorProduct.comm S U.space W.space
          (U.cartanOperator W κ (U.seriesOperator W θ (v ⊗ₜ w))) =
        ∑ a ∈ s, (θ a).sum fun b r =>
          (r * (κ (x + (a.map R.root).sum) (y - (a.map R.root).sum) : S)) •
            (W.monomialF b w ⊗ₜ[S] U.monomialE a v) := fun {x y v w} hv hw => by
    rw [U.seriesOperator_tmul W θ hs, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [map_smul, map_smul, U.cartanOperator_tmul W κ (U.monomialE_mem a hv)
      (W.monomialF_mem b hw), map_smul, TensorProduct.comm_tmul, smul_smul,
      ((hθ a b hb).map R.root).sum_eq]
  refine ⟨fun h => LinearMap.congr_fun (g := (TensorProduct.comm S U.space W.space).toLinearMap ∘ₗ
    U.cartanOperator W κ ∘ₗ U.seriesOperator W θ) (U.ext_tensor W fun x y v hv w hw => ?_),
    fun h x y v hv w hw => ⟨s, fun a ha => by simp [hs a ha], (h _).trans (key hv hw)⟩⟩
  exact (h.apply_eq hv hw fun a ha => by simp [hs a ha]).trans (key hv hw).symm

/-- Morphisms of weight representations commute with the action of a series. -/
theorem map_seriesOperator (hinj : Function.Injective R.rootHom) (f : U ⟶ U') (g : W ⟶ W')
    (t : U.space ⊗[S] W.space) :
    TensorProduct.map f.toLinearMap g.toLinearMap (U.seriesOperator W θ t) =
      U'.seriesOperator W' θ (TensorProduct.map f.toLinearMap g.toLinearMap t) := by
  classical
  obtain ⟨s, hs⟩ := U.exists_monomialE_support hinj
  obtain ⟨s', hs'⟩ := U'.exists_monomialE_support hinj
  have hE : ∀ a v, f.toLinearMap (U.monomialE a v) = U'.monomialE a (f.toLinearMap v) := by
    intro a v
    induction a with
    | nil => rfl
    | cons i a ih => exact (f.comm_E i _).trans (congrArg _ ih)
  have hF : ∀ a v, g.toLinearMap (W.monomialF a v) = W'.monomialF a (g.toLinearMap v) := by
    intro a v
    induction a with
    | nil => rfl
    | cons i a ih => exact (g.comm_F i _).trans (congrArg _ ih)
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t t' h h' => simp only [map_add, h, h']
  | tmul v w =>
    rw [U.seriesOperator_tmul W θ (s := s ∪ s') fun a ha => hs a fun h =>
        ha (Finset.mem_union_left _ h), TensorProduct.map_tmul,
      U'.seriesOperator_tmul W' θ (s := s ∪ s') fun a ha => hs' a fun h =>
        ha (Finset.mem_union_right _ h), map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finsupp.sum, map_sum, map_smul, TensorProduct.map_tmul, hE, hF]

open Classical in
/-- The part of the value of a homogeneous series that raises the first weight by `n α_i`. -/
theorem map_weightScalar_seriesOperator (hinj : Function.Injective R.rootHom)
    (hθ : ∀ a, ∀ b ∈ (θ a).support, a.Perm b) (i : I) (n : ℕ) {x : X} {v : U.space}
    (hv : v ∈ U.weightSpace x) (w : W.space) :
    TensorProduct.map (U.weightScalar fun y => if y = x + n • R.root i then 1 else 0) LinearMap.id
        (U.seriesOperator W θ (v ⊗ₜ w)) =
      θ (List.replicate n i) (List.replicate n i) •
        ((U.E i ^ n) v ⊗ₜ[S] (W.F i ^ n) w) := by
  obtain ⟨s, hs⟩ := U.exists_monomialE_support hinj
  have hE : U.monomialE (List.replicate n i) = U.E i ^ n := by
    simp [Canon.WeightRepresentation.monomialE]
  have hF : W.monomialF (List.replicate n i) = W.F i ^ n := by
    simp [Canon.WeightRepresentation.monomialF]
  have hP := fun a => U.weightScalar_apply (fun y => if y = x + n • R.root i then 1 else 0)
    (U.monomialE_mem a hv)
  rw [U.seriesOperator_tmul W θ (s := insert (List.replicate n i) s) fun a ha => hs a fun h =>
      ha (Finset.mem_insert_of_mem h), map_sum,
    Finset.sum_eq_single (List.replicate n i) (fun a _ ha => ?_)
      fun h => absurd (Finset.mem_insert_self _ _) h]
  · rw [Finsupp.sum, Finset.sum_subset (s₂ := {List.replicate n i}) (fun b hb => by
      rw [Finset.mem_singleton]
      exact List.perm_replicate.1 (hθ _ b hb).symm) (fun b _ hb => by
        simp [Finsupp.notMem_support_iff.1 hb]), Finset.sum_singleton, map_smul,
      TensorProduct.map_tmul, hP, if_pos (by simp), one_smul, hE, hF, LinearMap.id_apply]
  · have hne : x + (a.map R.root).sum ≠ x + n • R.root i := fun h => ha <| by
      have h' : R.rootHom (Canon.RootDatum.TriangularModel.Pos.wordDegree a) =
          R.rootHom (Canon.RootDatum.TriangularModel.Pos.wordDegree (List.replicate n i)) := by
        rw [Canon.WeightRepresentation.rootHom_wordDegree,
          Canon.WeightRepresentation.rootHom_wordDegree, add_left_cancel h]
        simp
      exact List.perm_replicate.1
        (Canon.wordDegree_eq_iff_perm.1 (hinj h'))
    simp only [Finsupp.sum, map_sum, map_smul, TensorProduct.map_tmul, hP, if_neg hne, zero_smul,
      TensorProduct.zero_tmul, smul_zero, Finset.sum_const_zero]

end Series
variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

variable {X Y X' Y' : FreeLusztigRep G k q}

/-- The weight spaces of a tensor product. -/
theorem tensorWeightSpace_eq (x : Λ) : (weightRep X).tensorWeightSpace (weightRep Y) x =
    (LusztigRep.tensorObj X.obj Y.obj).weight x := by
  refine le_antisymm ((weightRep X).tensorWeightSpace_le (weightRep Y) fun a b h v hv w hw =>
    h ▸ Submodule.tmul_mem_tensorGrading hv hw) (Submodule.span_le.2 ?_)
  rintro _ ⟨a, b, rfl, v, hv, w, hw, rfl⟩
  exact (weightRep X).tmul_mem_tensorWeightSpace (weightRep Y) hv hw

/-- A morphism between tensor products of objects of `Rep_q(G)` is a morphism between the tensor
products of the weight representations. -/
def tensorHom (f : X ⊗ Y ⟶ X' ⊗ Y') :
    (weightRep X).tensor (weightRep Y) ⟶ (weightRep X').tensor (weightRep Y') where
  toLinearMap := f.hom.1
  map_mem x t ht := (tensorWeightSpace_eq x).ge (f.hom.2.2 x t ((tensorWeightSpace_eq x).le ht))
  comm_E i t := by
    have h : ∀ (X Y : FreeLusztigRep G k q), (weightRep X).tensorE (weightRep Y) i =
        RestrictedUq.tensorRep G.isFiniteType X.obj.ρ Y.obj.ρ
          (RestrictedUq.E G.latticeDatum k q i 1) := fun X Y => by
      rw [RestrictedUq.tensorRep_E_one]
      exact TensorProduct.ext' fun v w => by
        rw [Canon.WeightRepresentation.tensorE_tmul, weightRep_K]
        rfl
    change f.hom.1 ((weightRep X).tensorE (weightRep Y) i t) =
      (weightRep X').tensorE (weightRep Y') i (f.hom.1 t)
    rw [h, h]
    exact LinearMap.congr_fun (f.hom.2.1 _) t
  comm_F i t := by
    have h : ∀ (X Y : FreeLusztigRep G k q), (weightRep X).tensorF (weightRep Y) i =
        RestrictedUq.tensorRep G.isFiniteType X.obj.ρ Y.obj.ρ
          (RestrictedUq.F G.latticeDatum k q i 1) := fun X Y => by
      rw [RestrictedUq.tensorRep_F_one]
      exact TensorProduct.ext' fun v w => by
        rw [Canon.WeightRepresentation.tensorF_tmul, weightRep_Kinv]
        rfl
    change f.hom.1 ((weightRep X).tensorF (weightRep Y) i t) =
      (weightRep X').tensorF (weightRep Y') i (f.hom.1 t)
    rw [h, h]
    exact LinearMap.congr_fun (f.hom.2.1 _) t

section Standard

variable {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
    RestrictedUq (RootDatum.rootLattice G.cartan) k q} {θ : List I → List I →₀ k}

/-- A standard series acts on each tensor product of objects of `Rep_q(G)` of finite rank as the
inverse of the quasi-R-matrix with its legs exchanged. -/
theorem mul_seriesOperator [IsDomain k] (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hΘ : RestrictedUq.IsQuasiRMatrix G.cartan k q Θ) (D : RibbonDatum G k q)
    (hθ : Canon.WeightRepresentation.IsStandardSeries (rootDatum G) q D.bicharacter θ)
    (X Y : FreeLusztigRep G k q) :
    (∑ᶠ ν, flipAction X.obj Y.obj (Θ ν)) * (weightRep X).seriesOperator (weightRep Y) θ = 1 := by
  have hfin := (G.isReductive_otherRootDatum (Equiv.refl I) (AddEquiv.refl Λ)).finiteType
  obtain ⟨b, hb⟩ := hθ.2.2.1
  set T := ∑ᶠ ν, flipAction X.obj Y.obj (Θ ν) with hT
  let c : Y.obj.V ⊗[k] X.obj.V →ₗ[k] X.obj.V ⊗[k] Y.obj.V :=
    (T * (weightRep X).cartanOperator (weightRep Y) fun x y => (D.bicharacter x y)⁻¹) ∘ₗ
      (TensorProduct.comm k Y.obj.V X.obj.V).toLinearMap
  have hc : IsLusztigBraidingInvAt D Θ X.obj Y.obj c := fun x y v w hv hw => by
    change T ((weightRep X).cartanOperator (weightRep Y) _ (v ⊗ₜ w)) = _
    rw [(weightRep X).cartanOperator_tmul (weightRep Y) _ hv hw, map_smul, hT,
      FreeLusztigRep.finsum_flipAction_apply X Y hΘ]
  obtain ⟨f, hf⟩ := FreeLusztigRep.exists_hom_of_isLusztigBraidingInvAt hΘ hc
  replace hf : (tensorHom f).toLinearMap = c := hf
  have h1 : (b.braiding (weightRep X) (weightRep Y)).hom ≫ tensorHom f = 𝟙 _ :=
    Canon.WeightRepresentation.hom_ext_singular hfin hq fun x v hv hE y w hw => by
      have hE' : ∀ (i : I) (n : ℕ), n ≠ 0 →
          X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0 := fun i n hn => by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        have h := LinearMap.congr_fun
          (congrArg X.obj.ρ (RestrictedUq.E_one_pow G.latticeDatum k q i (m + 1))) v
        have : Module.Free k X.obj.V := X.property.2
        rw [map_pow, map_smul, pow_succ, Module.End.mul_apply,
          show X.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0 from hE i, map_zero,
          LinearMap.smul_apply] at h
        exact (smul_eq_zero.1 h.symm).resolve_left (FreeLusztigRep.qFactorial_pow_ne_zero
          (fun n hn => hq n (Nat.pos_of_ne_zero hn)) i _)
      rw [Canon.WeightRepresentation.comp_toLinearMap, hf, LinearMap.comp_apply,
        (hb _ _).apply_singular hθ.1 hv hE hw, map_smul, hc x y v w hv hw,
        LusztigRep.finsum_flipAction_tmul_of_forall_E_eq_zero X.obj Y.obj hΘ hv hw hE', smul_smul,
        Units.mul_inv, one_smul]
      rfl
  have hinv : ∀ t, (weightRep X).cartanOperator (weightRep Y) (fun x y => (D.bicharacter x y)⁻¹)
      ((weightRep X).cartanOperator (weightRep Y) D.bicharacter t) = t :=
    LinearMap.congr_fun (g := LinearMap.id) ((weightRep X).ext_tensor (weightRep Y)
      (f := (weightRep X).cartanOperator (weightRep Y) (fun x y => (D.bicharacter x y)⁻¹) ∘ₗ
        (weightRep X).cartanOperator (weightRep Y) D.bicharacter) fun x y v hv w hw => by
      rw [LinearMap.comp_apply, (weightRep X).cartanOperator_tmul (weightRep Y) _ hv hw, map_smul,
        (weightRep X).cartanOperator_tmul (weightRep Y) _ hv hw, smul_smul, Units.mul_inv, one_smul,
        LinearMap.id_apply])
  refine LinearMap.ext fun t => ?_
  have h2 := LinearMap.congr_fun (congrArg Canon.WeightRepresentation.Hom.toLinearMap h1) t
  rw [Canon.WeightRepresentation.comp_toLinearMap, hf, LinearMap.comp_apply,
    (isSeriesMap_iff (rootHom_injective G) hθ.2.1).1 (hb _ _)] at h2
  exact (congrArg T ((hinv _).symm.trans (congrArg _
    ((TensorProduct.comm k X.obj.V Y.obj.V).symm_apply_apply _).symm))).trans h2

end Standard

section Field

variable {F : Type u} [Field F] {p : Fˣ}

/-- **Standard series.** Let `G` be a connected reductive group, `q` an element of a field that is
no root of unity and `q^B` the bicharacter of a form `B` on the weight lattice. A series `θ` is
standard for `q^B` exactly when its constant term is `1`, its terms pair words with the same
letters, and on every tensor product of two objects of `Rep_q(G)` of finite rank it acts as the
inverse of the official quasi-R-matrix with its legs exchanged. -/
theorem isStandardSeries_iff (hp : ∀ n : ℕ, 0 < n → p ^ n ≠ 1) (D : RibbonDatum G F p)
    {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice G.cartan) F p ⊗[F]
      RestrictedUq (RootDatum.rootLattice G.cartan) F p}
    (hΘ : RestrictedUq.IsQuasiRMatrix G.cartan F p Θ) (θ : List I → List I →₀ F) :
    Canon.WeightRepresentation.IsStandardSeries (rootDatum G) p D.bicharacter θ ↔
      θ [] = Finsupp.single [] 1 ∧ (∀ a, ∀ b ∈ (θ a).support, a.Perm b) ∧
        ∀ X Y : FreeLusztigRep G F p, (∑ᶠ ν, flipAction X.obj Y.obj (Θ ν)) *
          (weightRep X).seriesOperator (weightRep Y) θ = 1 := by
  have hinj := rootHom_injective G
  refine ⟨fun h => ⟨h.1, h.2.1, fun X Y => mul_seriesOperator hp hΘ D h X Y⟩,
    fun ⟨h0, hperm, h⟩ => ?_⟩
  obtain ⟨θ₁, hθ₁⟩ := exists_isCanonicalSeries (G.otherCartan (Equiv.refl I)) hp
  obtain ⟨b, hb⟩ := Canon.WeightRepresentation.exists_braidedCategory
    (R := rootDatum G) (κ := D.bicharacter)
    (G.isReductive_otherRootDatum (Equiv.refl I) (AddEquiv.refl Λ)).finiteType hp
    (fun x x' y => by simp [RibbonDatum.bicharacter, zpow_add])
    (fun x y => by rw [RibbonDatum.bicharacter, D.form_symm, RibbonDatum.bicharacter])
    hinj hθ₁ fun i x => by
      rw [RibbonDatum.bicharacter, D.form_symm]
      change D.qRoot ^ D.form x (G.root i) = (p ^ G.cartan.d i) ^ G.coroot i x
      rw [D.form_root, zpow_mul, D.qRoot_zpow, ReductiveDatum.rootPairing, AddMonoidHom.smul_apply,
        smul_eq_mul, zpow_mul, zpow_natCast]
  obtain ⟨θ₀, hθ₀⟩ := (hb (𝟙_ _) (𝟙_ _)).2.2.2.1
  have hop : ∀ U W : Canon.WeightRepresentation (rootDatum G) p,
      U.seriesOperator W θ = U.seriesOperator W θ₀ := fun U W => by
    obtain ⟨m, M, f, g, hfg⟩ := exists_sum_comp_eq_id hp U
    obtain ⟨n, N, f', g', hfg'⟩ := exists_sum_comp_eq_id hp W
    have hs : ∀ t, ∑ k, ∑ l, TensorProduct.map (g k).toLinearMap (g' l).toLinearMap
        (TensorProduct.map (f k).toLinearMap (f' l).toLinearMap t) = t := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [map_add, Finset.sum_add_distrib, ht, ht']
      | tmul u w =>
        conv_rhs => rw [← hfg u, ← hfg' w, TensorProduct.sum_tmul]
        simp only [TensorProduct.map_tmul, TensorProduct.tmul_sum]
    refine LinearMap.ext fun t => ?_
    rw [← hs (U.seriesOperator W θ t), ← hs (U.seriesOperator W θ₀ t)]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => congrArg _ ?_
    rw [map_seriesOperator hinj, map_seriesOperator hinj, left_inv_eq_right_inv
      (mul_eq_one_comm.1 (h (M k) (N l))) (mul_seriesOperator hp hΘ D hθ₀ (M k) (N l))]
  refine ⟨h0, hperm, ⟨b, fun U W => (isSeriesMap_iff hinj hperm).2 fun t => ?_⟩, fun i n hU => ?_⟩
  · rw [hop]
    exact (isSeriesMap_iff hinj hθ₀.2.1).1 ((hb U W).2.2.2.2 θ₀ hθ₀) t
  · classical
    obtain ⟨U, hU'⟩ := hU
    obtain ⟨x, v, hv, hne⟩ : ∃ x, ∃ v ∈ U.weightSpace x, (U.E i ^ n) v ≠ 0 := by
      by_contra! hcon
      exact hU' (U.ext_weight hcon)
    have h1 := map_weightScalar_seriesOperator (W := U.exchanged) hinj hperm i n hv v
    have h2 := map_weightScalar_seriesOperator (W := U.exchanged) hinj hθ₀.2.1 i n hv v
    rw [hop, h2] at h1
    replace h1 : θ₀ (List.replicate n i) (List.replicate n i) •
        ((U.E i ^ n) v ⊗ₜ[F] (U.E i ^ n) v) = θ (List.replicate n i) (List.replicate n i) •
        ((U.E i ^ n) v ⊗ₜ[F] (U.E i ^ n) v) := h1
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual F U.space, φ ((U.E i ^ n) v) ≠ 0 := by
      by_contra! hcon
      exact hne ((Module.forall_dual_apply_eq_zero_iff F _).1 hcon)
    have h3 := congrArg (LinearMap.mul' F F ∘ₗ TensorProduct.map φ φ) h1
    rw [map_smul, map_smul] at h3
    rw [← hθ₀.2.2.2 i n ⟨U, hU'⟩, smul_left_injective F (mul_ne_zero hφ hφ) h3]

/-- **Roots of unity.** Where some `q_i` is neither `1` nor `-1`, a standard series exists only if
`q` is no root of unity: otherwise some `[n]_i !` vanishes, and the normalisation at
`E_i ^ n ⊗ F_i ^ n` cannot hold. -/
theorem pow_ne_one_of_isStandardSeries {i : I} (hi : (p ^ G.cartan.d i) ^ 2 ≠ 1)
    {κ : Λ → Λ → Fˣ} {θ : List I → List I →₀ F}
    (hθ : Canon.WeightRepresentation.IsStandardSeries (rootDatum G) p κ θ) {n : ℕ} (hn : 0 < n) :
    p ^ n ≠ 1 := by
  intro h
  set v := p ^ G.cartan.d i
  have hne : (v : F) - ((v⁻¹ : Fˣ) : F) ≠ 0 := fun h0 => hi <| by
    rw [sub_eq_zero, Units.val_inj, eq_inv_iff_mul_eq_one] at h0
    rw [pow_two, h0]
  have hm := (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, h⟩).pow.pow.orderOf_pos (x := v ^ 2)
  set m := orderOf (v ^ 2)
  have h1 : (v ^ 2) ^ m = 1 := pow_orderOf_eq_one _
  have h2 := Canon.sub_inv_mul_qNat v m
  have h3 : v ^ (m : ℤ) = v ^ (-(m : ℤ)) := by
    rw [zpow_neg, eq_inv_iff_mul_eq_one, zpow_natCast, ← pow_add, ← two_mul, pow_mul, h1]
  rw [h3, sub_self] at h2
  have h4 := hθ.2.2.2 i m (exists_E_pow_ne_zero p i m)
  change Canon.qFactorial v m * _ = ((v ^ (m * (m - 1) / 2) : Fˣ) : F) *
    ((v : F) - ((v⁻¹ : Fˣ) : F)) ^ m at h4
  have h5 : Canon.qFactorial v m = 0 := Finset.prod_eq_zero (Finset.mem_range.2
    (Nat.sub_one_lt hm.ne')) (by
      rw [Nat.sub_one_add_one hm.ne', Canon.qInt_natCast]
      exact (mul_eq_zero.1 h2).resolve_left hne)
  rw [h5, zero_mul, eq_comm, mul_eq_zero] at h4
  exact h4.elim (Units.ne_zero _) (pow_ne_zero _ hne)

end Field

end Published3.Links.StandardSeries
