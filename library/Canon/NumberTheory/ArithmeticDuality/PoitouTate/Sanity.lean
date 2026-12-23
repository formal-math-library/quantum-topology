import Canon.NumberTheory.ArithmeticDuality.PoitouTate

noncomputable section

universe u

open CategoryTheory MeasureTheory
open scoped RestrictedProduct

namespace groupCohomology

/-- `H^0(H,M) → Ĥ^0(H,M)` is onto for a finite group `H`: it is the quotient map
`M^H → M^H / N_H M` (so the archimedean `H^0` localisation is the quotient, not `0`). -/
theorem surjective_toTateCohomology_zero {k H : Type u} [CommRing k] [Group H] [Fintype H]
    (B : Rep.{u} k H) : Function.Surjective (toTateCohomology B 0).hom := by
  have hiso : ∀ {S₁ S₂ : ShortComplex (ModuleCat.{u} k)} {_ : S₁.HasHomology}
      {_ : S₂.HasHomology} (e : S₁ ≅ S₂),
      Epi (ShortComplex.homologyMap e.hom) ∧ Epi (ShortComplex.homologyMap e.inv) :=
    fun _ => ⟨inferInstance, inferInstance⟩
  have h1 : IsIso (ShortComplex.cyclesMap (toTateComplexZero B)) :=
    ShortComplex.isIso_cyclesMap_of_isIso_of_mono' _ (inferInstanceAs (IsIso (𝟙 _)))
      (inferInstanceAs (Mono (𝟙 _)))
  have h2 : Epi (ShortComplex.homologyMap (toTateComplexZero B)) :=
    ShortComplex.epi_homologyMap_of_epi_cyclesMap' _ inferInstance
  have : Epi (toTateCohomology B 0) := by
    show Epi (_ ≫ ShortComplex.homologyMap (toTateComplexZero B) ≫ _)
    exact epi_comp' (hiso _).1 (epi_comp' h2 (hiso _).2)
  exact (ModuleCat.epi_iff_surjective _).1 this

end groupCohomology

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
  (hA : Continuous fun p : G × A => A.ρ p.1 p.2)
  {V : Type*} {Gv : V → Type u} [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)]
  [∀ v, IsTopologicalGroup (Gv v)] (ι : ∀ v, Gv v →ₜ* G)
  (I : ∀ v, Subgroup (Gv v)) [∀ v, (I v).Normal]
  {W : Type*} {Gw : W → Type u} [∀ w, Group (Gw w)] [∀ w, Fintype (Gw w)] (κ : ∀ w, Gw w →* G)

/-- At a place whose local group is `G_S` itself (`ι = id`), localisation is the identity. -/
theorem localization_id (r : ℕ) :
    localization A hA (fun _ : Unit => ContinuousMonoidHom.id G) () r = 𝟙 _ := by
  have h : inhomogeneousCochainsMap (Rep.res (ContinuousMonoidHom.id G).toMonoidHom A) _ hA
      (ContinuousMonoidHom.id G) (𝟙 _) continuous_id = 𝟙 _ :=
    HomologicalComplex.hom_ext _ _ fun n =>
      ModuleCat.hom_ext (LinearMap.ext fun x => ContinuousMap.ext fun g => rfl)
  exact (congrArg (fun f => HomologicalComplex.homologyMap f r) h).trans
    (HomologicalComplex.homologyMap_id _ _)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [ContinuousConstSMul k A] in
/-- At a complex place (`G_w = 1`), `H^0(ℂ, M) = Ĥ^0(1, M) = 0` (Tate's modification), although
`H^0(1, M) = M`. -/
theorem subsingleton_archLocalCohomology_zero :
    Subsingleton (archLocalCohomology A (fun _ : Unit => (1 : PUnit.{u + 1} →* G)) () 0) := by
  refine ModuleCat.subsingleton_of_isZero (HomologicalComplex.ExactAt.isZero_homology ?_)
  refine ((tateComplex _).exactAt_iff' (-1) 0 1 (by simp) (by simp)).2 ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro x _
  refine ⟨Finsupp.single default (x default), ?_⟩
  show (Rep.tateNorm _).hom _ = x
  rw [Rep.tateNorm_eq]
  funext i
  rw [Subsingleton.elim i default]
  simp [Representation.norm]

omit [IsTopologicalGroup G] in
/-- `H^r_un(K_v,M)` is exactly the image of inflation from `H^r(G_v/I_v, M^{I_v})`. -/
theorem mem_unramifiedCohomology_iff (v : V) (r : ℕ) (x : localCohomology A hA ι v r) :
    x ∈ unramifiedCohomology A hA ι I v r ↔
      ∃ y, (inflation (Rep.res (ι v).toMonoidHom A)
        (by exact hA.comp ((map_continuous (ι v)).prodMap continuous_id)) (I v) r).hom y = x :=
  LinearMap.mem_range

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- A cochain map of `ℕ`-indexed complexes is surjective on `H^0` when every `0`-cocycle of the
target is the image of a `0`-cocycle of the source. -/
theorem surjective_homologyMap_zero {L K : CochainComplex (ModuleCat.{u} k) ℕ} (φ : L ⟶ K)
    (h : ∀ y, (K.d 0 1).hom y = 0 → ∃ x, (L.d 0 1).hom x = 0 ∧ (φ.f 0).hom x = y) :
    Function.Surjective (HomologicalComplex.homologyMap φ 0).hom := by
  intro c
  have hK : K.d 0 0 = 0 := K.shape 0 0 (Nat.succ_ne_zero 0)
  obtain ⟨z, rfl⟩ : ∃ z, (K.homologyπ 0).hom z = c :=
    ⟨(K.isoHomologyπ 0 0 CochainComplex.prev_nat_zero hK).inv.hom c,
      congrArg (fun f => f.hom c) (K.isoHomologyπ 0 0 CochainComplex.prev_nat_zero hK).inv_hom_id⟩
  have hz : (K.d 0 1).hom ((K.iCycles 0).hom z) = 0 := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] using congrArg (fun f => f.hom z) (K.iCycles_d 0 1)
  obtain ⟨x, hx, hφx⟩ := h _ hz
  have hl : ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x) ≫ L.d 0 1 = 0 := by
    ext1
    refine LinearMap.ext_ring ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply, one_smul, ModuleCat.hom_zero, LinearMap.zero_apply]
    exact hx
  refine ⟨(L.homologyπ 0).hom ((L.liftCycles _ 1 (CochainComplex.next ℕ 0) hl).hom 1), ?_⟩
  have hmono : Function.Injective (K.iCycles 0).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have key : (HomologicalComplex.cyclesMap φ 0).hom
      ((L.liftCycles _ 1 (CochainComplex.next ℕ 0) hl).hom 1) = z := by
    apply hmono
    have h1 := congrArg (fun f => f.hom ((L.liftCycles _ 1 (CochainComplex.next ℕ 0) hl).hom 1))
      (HomologicalComplex.cyclesMap_i φ 0)
    have h2 := congrArg (fun f => f.hom (1 : k)) (L.liftCycles_i _ 1 (CochainComplex.next ℕ 0) hl)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
    rw [h1, h2, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul, hφx]
  have h3 := congrArg (fun f => f.hom ((L.liftCycles _ 1 (CochainComplex.next ℕ 0) hl).hom 1))
    (HomologicalComplex.homologyπ_naturality φ 0)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h3
  rw [h3, key]

omit [IsTopologicalGroup G] in
/-- `H^0_un(K_v,M) = H^0(K_v,M)`: every `G_v`-invariant of `M` is `I_v`-invariant, so inflation
from `H^0(G_v/I_v, M^{I_v})` is onto. -/
theorem unramifiedCohomology_zero_eq_top (v : V) : unramifiedCohomology A hA ι I v 0 = ⊤ := by
  refine LinearMap.range_eq_top.2 (surjective_homologyMap_zero _ fun y hy => ?_)
  change C(Fin 0 → Gv v, Rep.res (ι v).toMonoidHom A) at y
  have hc : ∀ x : Fin 0 → Gv v, y x = y Fin.elim0 := fun x => congrArg y (Subsingleton.elim _ _)
  have hinv : ∀ g : Gv v, A.ρ (ι v g) (y Fin.elim0) = y Fin.elim0 := by
    intro g
    have := congrArg (fun f : C(Fin 1 → Gv v, Rep.res (ι v).toMonoidHom A) => f fun _ => g) hy
    change (_root_.inhomogeneousCochains.d (Rep.res (ι v).toMonoidHom A) 0).hom y (fun _ => g)
      = 0 at this
    simp only [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, hc,
      Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, add_zero, MonoidHom.coe_comp,
      Function.comp_apply, ContinuousMonoidHom.coe_toMonoidHom] at this
    rwa [← sub_eq_add_neg, sub_eq_zero] at this
  refine ⟨⟨fun _ => ⟨y Fin.elim0, fun i => hinv i⟩, continuous_const⟩, ?_, ?_⟩
  · refine ContinuousMap.ext fun q => Subtype.ext ?_
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (q 0)
    show ((_root_.inhomogeneousCochains.d ((Rep.res (ι v).toMonoidHom A).quotientToInvariants
      (I v)) 0).hom (fun _ => ⟨y Fin.elim0, fun i => hinv i⟩) q).1 = (0 : A)
    simp only [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, add_zero, ← hg]
    rw [Submodule.coe_add, Submodule.coe_neg]
    change A.ρ (ι v g) (y Fin.elim0) + -y Fin.elim0 = 0
    rw [hinv, add_neg_cancel]
  · exact ContinuousMap.ext fun g => (hc g).symm

omit [IsTopologicalGroup G] in
/-- With trivial inertia (`I_v = 1`) every class is unramified: `H^r_un(K_v,M) = H^r(K_v,M)` in
every degree, inflation along `G_v → G_v/1` being an isomorphism. -/
theorem unramifiedCohomology_eq_top_of_bot (v : V) (r : ℕ) :
    unramifiedCohomology A hA ι (fun v => (⊥ : Subgroup (Gv v))) v r = ⊤ := by
  have key : ∀ {L K : CochainComplex (ModuleCat.{u} k) ℕ} (φ : L ⟶ K),
      (∀ n, Function.Bijective (φ.f n).hom) →
        Function.Surjective (HomologicalComplex.homologyMap φ r).hom := by
    intro L K φ hφ
    have : ∀ n, IsIso (φ.f n) := fun n => (ConcreteCategory.isIso_iff_bijective _).2 (hφ n)
    have : IsIso φ := HomologicalComplex.Hom.isIso_of_components φ
    exact (ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap φ r)).2
  have hmk : Function.Injective (QuotientGroup.mk : Gv v → Gv v ⧸ (⊥ : Subgroup (Gv v))) :=
    fun a b h => by rwa [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one] at h
  have hout : ∀ g : Gv v, (QuotientGroup.mk g : Gv v ⧸ (⊥ : Subgroup (Gv v))).out = g :=
    fun g => hmk (QuotientGroup.out_eq' _)
  have hq : ∀ {n : ℕ} (q : Fin n → Gv v ⧸ (⊥ : Subgroup (Gv v))),
      (fun i => (QuotientGroup.mk (q i).out : Gv v ⧸ (⊥ : Subgroup (Gv v)))) = q :=
    fun q => funext fun i => QuotientGroup.out_eq' _
  refine LinearMap.range_eq_top.2 (key _ fun n => ⟨fun x x' hxx' => ?_, fun y => ?_⟩)
  · change C(Fin n → Gv v ⧸ (⊥ : Subgroup (Gv v)),
      (Rep.res (ι v).toMonoidHom A).quotientToInvariants ⊥) at x x'
    refine ContinuousMap.ext fun q => Subtype.ext ?_
    have h := congrArg (fun f : C(Fin n → Gv v, Rep.res (ι v).toMonoidHom A) =>
      f fun i => (q i).out) hxx'
    change (x fun i => QuotientGroup.mk (q i).out).1 =
      (x' fun i => QuotientGroup.mk (q i).out).1 at h
    rwa [hq] at h
  · change C(Fin n → Gv v, Rep.res (ι v).toMonoidHom A) at y
    refine ⟨⟨fun q => ⟨y fun i => (q i).out, fun i => ?_⟩, ?_⟩, ?_⟩
    · rw [show i = 1 from Subtype.ext (Subgroup.mem_bot.1 i.2), map_one, Module.End.one_apply]
    · refine continuous_induced_rng.2 ((IsOpenQuotientMap.piMap fun _ =>
        QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff.1 ?_)
      convert y.continuous using 1
      exact funext fun g => congrArg y (funext fun i => hout (g i))
    · exact ContinuousMap.ext fun g => congrArg y (funext fun i => hout (g i))

omit [IsTopologicalGroup G] in
/-- Every family of unramified classes is an element of `P^r_S(K,M)`. -/
theorem exists_restrictedProductCohomology (r : ℕ) (y : ∀ v, unramifiedCohomology A hA ι I v r) :
    ∃ x : RestrictedProductCohomology A hA ι I κ r, (∀ v, x.1 v = y v) ∧ x.2 = 0 :=
  ⟨(RestrictedProduct.mk (fun v => (y v : localCohomology A hA ι v r))
    (Filter.Eventually.of_forall fun v => (y v).2), 0), fun _ => rfl, rfl⟩

omit [IsTopologicalGroup G] in
/-- An element of `P^r_S(K,M)` is unramified at all but finitely many `v`. -/
theorem eventually_mem_unramifiedCohomology (r : ℕ)
    (x : RestrictedProductCohomology A hA ι I κ r) :
    ∀ᶠ v in Filter.cofinite, x.1 v ∈ unramifiedCohomology A hA ι I v r :=
  x.1.2

omit [IsTopologicalGroup G] in
/-- `P^0_S(K,M) = ∏_v H^0(K_v,M) × ∏_w Ĥ^0(K_w,M)`: every family of local classes in degree `0`
is an element of `P^0_S`, because `H^0_un(K_v,M) = H^0(K_v,M)` at every `v`. -/
theorem exists_restrictedProductCohomology_zero (y : ∀ v, localCohomology A hA ι v 0)
    (z : ∀ w, archLocalCohomology A κ w 0) :
    ∃ x : RestrictedProductCohomology A hA ι I κ 0, (∀ v, x.1 v = y v) ∧ x.2 = z :=
  ⟨(RestrictedProduct.mk y (Filter.Eventually.of_forall fun v => by
    rw [unramifiedCohomology_zero_eq_top]; exact Submodule.mem_top), z), fun _ => rfl, rfl⟩

/-- The `v`-component of `β^r(x)` is the localisation of `x` at `v`. -/
theorem localizationMap_apply_fst (r : ℕ) (h : ∀ x, ∀ᶠ v in Filter.cofinite,
      (localization A hA ι v r).hom x ∈ unramifiedCohomology A hA ι I v r)
    (x : inhomogeneousCohomology A hA r) (v : V) :
    (localizationMap A hA ι I κ r h x).1 v = (localization A hA ι v r).hom x :=
  rfl

/-- If some place of `S` has local group `G_S` itself (`ι = id`), `β^r` is injective. -/
theorem localizationMap_injective_of_id (I : Unit → Subgroup G) [∀ v, (I v).Normal] (r : ℕ)
    (h : ∀ x, ∀ᶠ v in Filter.cofinite,
      (localization A hA (fun _ : Unit => ContinuousMonoidHom.id G) v r).hom x ∈
        unramifiedCohomology A hA (fun _ : Unit => ContinuousMonoidHom.id G) I v r) :
    Function.Injective
      (localizationMap A hA (fun _ : Unit => ContinuousMonoidHom.id G) I κ r h) := by
  intro x y hxy
  have h1 := congrArg (fun z => z.1 ()) hxy
  change (localization A hA _ () r).hom x = (localization A hA _ () r).hom y at h1
  rwa [localization_id] at h1

/-- `Ш^r_S(K,M) = Ker(β^r : H^r(G_S,M) → P^r_S(K,M))`. -/
theorem ker_localizationMap (r : ℕ) (h : ∀ x, ∀ᶠ v in Filter.cofinite,
      (localization A hA ι v r).hom x ∈ unramifiedCohomology A hA ι I v r) :
    LinearMap.ker (localizationMap A hA ι I κ r h) = tateShafarevich A hA ι κ r := by
  ext x
  simp only [LinearMap.mem_ker, tateShafarevich]
  constructor
  · intro hx
    have h1 := congrArg Prod.fst hx
    have h2 := congrArg Prod.snd hx
    exact Prod.ext (funext fun v => congrArg (fun y => y v) h1) h2
  · intro hx
    have h1 := congrArg Prod.fst hx
    have h2 := congrArg Prod.snd hx
    refine Prod.ext ?_ h2
    ext v
    exact congrFun h1 v

/-- If some place of `S` has local group `G_S` itself, `Ш^r_S = 0`. -/
theorem tateShafarevich_eq_bot_of_id (r : ℕ) :
    tateShafarevich A hA (fun _ : Unit => ContinuousMonoidHom.id G) κ r = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  have h1 : (localization A hA (fun _ : Unit => ContinuousMonoidHom.id G) () r).hom x = 0 :=
    congrFun (congrArg Prod.fst (LinearMap.mem_ker.1 hx)) ()
  rw [localization_id] at h1
  exact h1

/-- With no places in `S`, every class is locally trivial: `Ш^r_∅ = H^r`. -/
theorem tateShafarevich_of_isEmpty [IsEmpty V] [IsEmpty W] (r : ℕ) :
    tateShafarevich A hA ι κ r = ⊤ :=
  eq_top_iff.2 fun _ _ => LinearMap.mem_ker.2 (Subsingleton.elim _ _)

variable (B : Rep.{u} k G) [TopologicalSpace B] [IsTopologicalAddGroup B] [ContinuousConstSMul k B]
  (hB : Continuous fun p : G × B => B.ρ p.1 p.2)
  {D : Type*} [AddCommGroup D] [Module k D]

/-- `λ^r` is the transpose of `β^s`: `λ(x)(y) = ⟨x, β(y)⟩`. -/
theorem dualityMap_apply (r s : ℕ) (hrs : r + s = 2)
    (pair : RestrictedProductCohomology B hB ι I κ r →ₗ[k]
      RestrictedProductCohomology A hA ι I κ s →ₗ[k] D)
    (h : ∀ x, ∀ᶠ v in Filter.cofinite,
      (localization A hA ι v s).hom x ∈ unramifiedCohomology A hA ι I v s)
    (x : RestrictedProductCohomology B hB ι I κ r) (y : inhomogeneousCohomology A hA s) :
    dualityMap A hA ι I κ B hB r s hrs pair h x y = pair x (localizationMap A hA ι I κ s h y) :=
  rfl

/-- `λ^r(x)` vanishes on `Ш^s_S(K,M)`. -/
theorem dualityMap_eq_zero_of_mem (r s : ℕ) (hrs : r + s = 2)
    (pair : RestrictedProductCohomology B hB ι I κ r →ₗ[k]
      RestrictedProductCohomology A hA ι I κ s →ₗ[k] D)
    (h : ∀ x, ∀ᶠ v in Filter.cofinite,
      (localization A hA ι v s).hom x ∈ unramifiedCohomology A hA ι I v s)
    (x : RestrictedProductCohomology B hB ι I κ r) (y : inhomogeneousCohomology A hA s)
    (hy : y ∈ tateShafarevich A hA ι κ s) :
    dualityMap A hA ι I κ B hB r s hrs pair h x y = 0 := by
  have h0 : localizationMap A hA ι I κ s h y = 0 := by
    rw [← LinearMap.mem_ker, ker_localizationMap]
    exact hy
  rw [dualityMap_apply, h0, map_zero]

/-- With no places in `S`, `P^s_S = 0`, so `λ^r = 0` for every pairing. -/
theorem dualityMap_of_isEmpty [IsEmpty V] [IsEmpty W] (r s : ℕ) (hrs : r + s = 2)
    (pair : RestrictedProductCohomology B hB ι I κ r →ₗ[k]
      RestrictedProductCohomology A hA ι I κ s →ₗ[k] D)
    (h : ∀ x, ∀ᶠ v in Filter.cofinite,
      (localization A hA ι v s).hom x ∈ unramifiedCohomology A hA ι I v s) :
    dualityMap A hA ι I κ B hB r s hrs pair h = 0 := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  have h0 : localizationMap A hA ι I κ s h y = 0 :=
    Prod.ext (RestrictedProduct.ext (h := fun v => isEmptyElim v)) (funext fun w => isEmptyElim w)
  rw [dualityMap_apply, h0, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- In degrees `(1,1)`: `(a ∪ b)(g₁,g₂) = φ(a(g₁), g₁·b(g₂))`. -/
theorem cochainCup_one_one {M P : Type*} [AddCommGroup M] [Module k M] [AddCommGroup P]
    [Module k P] {N : Rep.{u} k G} (φ : M →ₗ[k] N →ₗ[k] P) (a : (Fin 1 → G) → M)
    (b : (Fin 1 → G) → N) (g : Fin 2 → G) :
    groupCohomology.cochainCup φ a b g = φ (a fun _ => g 0) (N.ρ (g 0) (b fun _ => g 1)) := by
  have h1 : (fun i : Fin 1 => g (Fin.castAdd 1 i)) = fun _ => g 0 := by
    funext i; fin_cases i; rfl
  have h2 : (fun j : Fin 1 => g (Fin.natAdd 1 j)) = fun _ => g 1 := by
    funext j; fin_cases j; rfl
  unfold groupCohomology.cochainCup
  rw [h1, h2]
  simp

section Class

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (E : Rep.{u} k H)
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul k E]
  (hE : Continuous fun p : H × E => E.ρ p.1 p.2)

open scoped Classical in
/-- `cochainClass` of a continuous cocycle `z ∈ Ker dⁿ` is the class of `z` in
`Zⁿ_cont / Bⁿ_cont`. -/
theorem cochainClass_eq_of_mem_ker (n : ℕ) (c : (Fin n → H) → E)
    (z : LinearMap.ker ((inhomogeneousCochains E hE).sc n).g.hom)
    (hz : ∀ g, (show C(Fin n → H, E) from z.1) g = c g) :
    cochainClass E hE n c =
      ((inhomogeneousCochains E hE).sc n).moduleCatHomologyIso.inv.hom
        (Submodule.Quotient.mk z) := by
  have h : ∃ z : LinearMap.ker ((inhomogeneousCochains E hE).sc n).g.hom,
      ∀ g, (show C(Fin n → H, E) from z.1) g = c g := ⟨z, hz⟩
  unfold cochainClass
  refine (dif_pos h).trans ?_
  congr 2
  exact Subtype.ext (ContinuousMap.ext fun g => (h.choose_spec g).trans (hz g).symm)

/-- `cochainClass` of a continuous cocycle is its cohomology class: for `x ∈ Zⁿ_cont(H,E)`,
`cochainClass x = [x]` (`homologyπ`). -/
theorem cochainClass_iCycles (n : ℕ) (x : (inhomogeneousCochains E hE).cycles n) :
    cochainClass E hE n
        (DFunLike.coe (F := C(Fin n → H, E)) (((inhomogeneousCochains E hE).iCycles n).hom x)) =
      ((inhomogeneousCochains E hE).homologyπ n).hom x := by
  set S := (inhomogeneousCochains E hE).sc n
  have hz : S.moduleCatLeftHomologyData.i.hom (S.moduleCatCyclesIso.hom.hom x) =
      S.iCycles.hom x := S.moduleCatCyclesIso_hom_i_apply x
  refine (cochainClass_eq_of_mem_ker E hE n _ (S.moduleCatCyclesIso.hom.hom x)
    fun g => congrArg (fun f : C(Fin n → H, E) => f g) hz).trans ?_
  have e : S.moduleCatCyclesIso.inv.hom (S.moduleCatCyclesIso.hom.hom x) = x :=
    congrArg (fun f => f.hom x) S.moduleCatCyclesIso.hom_inv_id
  exact (S.moduleCatCyclesIso_inv_π_apply (S.moduleCatCyclesIso.hom.hom x)).symm.trans
    (congrArg S.homologyπ.hom e)

/-- A continuous cochain `f` with `df = 0` is a continuous cocycle: it lies in `Zⁿ_cont(H,E)`. -/
theorem exists_iCycles_eq (n : ℕ) (f : C(Fin n → H, E))
    (hf : (_root_.inhomogeneousCochains.d E n).hom ⇑f = 0) :
    ∃ x : (inhomogeneousCochains E hE).cycles n,
      DFunLike.coe (F := C(Fin n → H, E)) (((inhomogeneousCochains E hE).iCycles n).hom x) =
        ⇑f := by
  set K := inhomogeneousCochains E hE
  have hl : ModuleCat.ofHom (LinearMap.toSpanSingleton k (K.X n) f) ≫ K.d n (n + 1) = 0 := by
    ext1
    refine LinearMap.ext_ring ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      ModuleCat.hom_zero, LinearMap.zero_apply]
    erw [LinearMap.toSpanSingleton_apply, one_smul]
    refine ContinuousMap.ext fun g => ?_
    simp only [K, inhomogeneousCochains, CochainComplex.of_d]
    exact congrFun hf g
  refine ⟨(K.liftCycles _ (n + 1) (CochainComplex.next ℕ n) hl).hom 1, ?_⟩
  have h2 := congrArg (fun φ => φ.hom (1 : k))
    (K.liftCycles_i _ (n + 1) (CochainComplex.next ℕ n) hl)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h2
  erw [h2, LinearMap.toSpanSingleton_apply, one_smul]

/-- The class of a difference of continuous cocycles is the difference of the classes. -/
theorem cochainClass_sub (n : ℕ) {c c' : (Fin n → H) → E} (hc : Continuous c) (hc' : Continuous c')
    (hd : (_root_.inhomogeneousCochains.d E n).hom c = 0)
    (hd' : (_root_.inhomogeneousCochains.d E n).hom c' = 0) :
    cochainClass E hE n (c - c') = cochainClass E hE n c - cochainClass E hE n c' := by
  obtain ⟨x, hx⟩ := exists_iCycles_eq E hE n ⟨c, hc⟩ hd
  obtain ⟨x', hx'⟩ := exists_iCycles_eq E hE n ⟨c', hc'⟩ hd'
  have h := cochainClass_iCycles E hE n (x - x')
  rw [map_sub, map_sub, ← cochainClass_iCycles, ← cochainClass_iCycles] at h
  have e : DFunLike.coe (F := C(Fin n → H, E))
      (((inhomogeneousCochains E hE).iCycles n).hom x -
        ((inhomogeneousCochains E hE).iCycles n).hom x') = c - c' := by
    funext g
    exact congrArg₂ (· - ·) (congrFun hx g) (congrFun hx' g)
  rw [e, hx, hx'] at h
  exact h

/-- A continuous cocycle of positive degree whose class is zero is the coboundary of a continuous
cochain. -/
theorem exists_d_eq_of_cochainClass_eq_zero (n : ℕ) {c : (Fin (n + 1) → H) → E} (hc : Continuous c)
    (hd : (_root_.inhomogeneousCochains.d E (n + 1)).hom c = 0)
    (h0 : cochainClass E hE (n + 1) c = 0) :
    ∃ b : C(Fin n → H, E), (_root_.inhomogeneousCochains.d E n).hom b = c := by
  obtain ⟨x, hx⟩ := exists_iCycles_eq E hE (n + 1) ⟨c, hc⟩ hd
  have h := cochainClass_iCycles E hE (n + 1) x
  rw [hx] at h
  have h1 : ((inhomogeneousCochains E hE).homologyπ (n + 1)).hom x = 0 := h.symm.trans h0
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ _
      ((inhomogeneousCochains E hE).toCycles_comp_homologyπ n (n + 1)))
      ((inhomogeneousCochains E hE).homologyIsCokernel n (n + 1) (by simp))) x h1
  refine ⟨b, ?_⟩
  have h2 := congrArg (fun φ => φ.hom b) ((inhomogeneousCochains E hE).toCycles_i n (n + 1))
  have h3 : ((inhomogeneousCochains E hE).iCycles (n + 1)).hom x =
      ((inhomogeneousCochains E hE).d n (n + 1)).hom b :=
    (congrArg ((inhomogeneousCochains E hE).iCycles (n + 1)).hom hb).symm.trans h2
  rw [h3] at hx
  rw [← show _ = c from hx]
  simp only [inhomogeneousCochains, CochainComplex.of_d]
  rfl

end Class

section ShaPairing

variable [Fintype V] {E : Rep.{u} k G} [TopologicalSpace E] [TopologicalSpace ((Rep.ihom A).obj E)]
  (Ev : ∀ v, Rep.{u} k (Gv v))
  [∀ v, TopologicalSpace (Ev v)] [∀ v, IsTopologicalAddGroup (Ev v)]
  [∀ v, ContinuousConstSMul k (Ev v)]
  (hEv : ∀ v, Continuous fun p : Gv v × Ev v => (Ev v).ρ p.1 p.2)
  (e : ∀ v, E →ₗ[k] Ev v) (inv : ∀ v, inhomogeneousCohomology (Ev v) (hEv v) 2 →ₗ[k] D)

omit [Fintype V] [IsTopologicalGroup G] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
  [∀ v, IsTopologicalGroup (Gv v)] [∀ v, IsTopologicalAddGroup (Ev v)]
  [∀ v, ContinuousConstSMul k (Ev v)] in
/-- The local cochain `c_v = e_v ∘ (β_v ∪ α'_v − γ_v)` is a `2`-cocycle of `G_v` when
`e_v : E → E_v` is `G_v`-equivariant: `d(β_v ∪ α'_v) = dβ_v ∪ α'_v = α_v ∪ α'_v = dγ_v`. -/
theorem d_cochainCup_sub_eq_zero (χ : ShaPairingChoice A ι E) (v : V)
    (he : ∀ (h : Gv v) (x : E), e v (E.ρ (ι v h) x) = (Ev v).ρ h (e v x)) :
    (_root_.inhomogeneousCochains.d (Ev v) 2).hom (fun g => e v
      (groupCohomology.cochainCup (N := Rep.res (ι v).toMonoidHom ((Rep.ihom A).obj E))
        LinearMap.applyₗ (χ.β v) (fun h => χ.α' fun i => ι v (h i)) g -
        χ.γ fun i => ι v (g i))) = 0 := by
  obtain ⟨b, hbc⟩ : ∃ b, ∀ x, χ.β v x = b :=
    ⟨χ.β v Fin.elim0, fun x => congrArg _ (Subsingleton.elim _ _)⟩
  have hF : (fun g : Fin 2 → Gv v => e v
      (groupCohomology.cochainCup (N := Rep.res (ι v).toMonoidHom ((Rep.ihom A).obj E))
        LinearMap.applyₗ (χ.β v) (fun h => χ.α' fun i => ι v (h i)) g -
        χ.γ fun i => ι v (g i))) = fun g => e v
      (DFunLike.coe (F := A →ₗ[k] E) (χ.α' fun i => ι v (g i)) b -
        χ.γ fun i => ι v (g i)) := by
    funext g
    have h0 : (fun j : Fin 2 => ι v (g (Fin.natAdd 0 j))) = fun i => ι v (g i) := by
      funext j; fin_cases j <;> rfl
    simp only [groupCohomology.cochainCup, hbc, List.ofFn_zero, List.prod_nil, map_one,
      Module.End.one_apply, h0]
    rfl
  rw [hF]
  funext g
  have hcn : ∀ j : Fin 3, (fun i => ι v (Fin.contractNth j (· * ·) g i)) =
      Fin.contractNth j (· * ·) (fun i => ι v (g i)) :=
    fun j => Fin.comp_contractNth _ _ (map_mul (ι v)) j g
  have hb := congrFun (χ.hβ v) (fun _ => g 0)
  have ha' := LinearMap.congr_fun (congrFun χ.hα' (fun i => ι v (g i))) b
  have hg := congrFun χ.hγ (fun i => ι v (g i))
  have h1 : (fun i : Fin 1 => ι v (g (Fin.castAdd 2 i))) = fun _ => ι v (g 0) := by
    funext i; fin_cases i; rfl
  have h2 : (fun j : Fin 2 => ι v (g (Fin.natAdd 1 j))) = fun i => ι v (g i.succ) := by
    funext j; fin_cases j <;> rfl
  simp only [inhomogeneousCochains.d_hom_apply, groupCohomology.cochainCup, Fin.sum_univ_succ,
    Fin.sum_univ_zero, hbc, h1, h2, hcn, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, add_zero, MonoidHom.coe_comp, Function.comp_apply] at hb ha' hg ⊢
  erw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, Rep.ihom_obj_ρ_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.zero_apply] at ha'
  erw [Rep.ihom_obj_ρ_apply, LinearMap.comp_apply, LinearMap.comp_apply] at hg
  simp only [Fin.val_zero, Fin.val_succ, zero_add, pow_one, neg_smul, one_smul,
    Nat.reduceAdd, even_two, Even.neg_pow, one_pow] at hb ha' hg ⊢
  set σ := ι v (g 0) with hσ
  set a0 := χ.α fun _ => σ with ha0
  set T : A →ₗ[k] E := χ.α' fun i => ι v (g i.succ) with hT
  change A.ρ σ b + -b = a0 at hb
  have hinv : A.ρ σ⁻¹ b + A.ρ σ⁻¹ a0 = b := by
    have hb' : b + a0 = A.ρ σ b := by rw [← hb]; abel
    rw [← map_add, hb', ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply]
  have hTb : E.ρ σ (T (A.ρ σ⁻¹ b)) + E.ρ σ (T (A.ρ σ⁻¹ a0)) = E.ρ σ (T b) := by
    rw [← map_add, ← map_add, hinv]
  rw [LinearMap.comp_apply] at ha' hg
  rw [← he, Pi.zero_apply]
  have ha'' := congrArg (e v) ha'
  have hg'' := congrArg (e v) hg
  have hTb2 := congrArg (e v) hTb
  simp only [map_add, map_neg, map_sub, map_smul, map_zero] at ha'' hg'' hTb2 ⊢
  linear_combination (norm := module) ha'' - hg'' - hTb2

omit [IsTopologicalGroup G] [IsTopologicalAddGroup A] [ContinuousConstSMul k A] in
/-- With `β_v = 0` the local cocycles are `−γ_v`: `⟨a,a'⟩ = Σ_v inv_v[−e_v ∘ γ_v]`. -/
theorem value_of_β_eq_zero (χ : ShaPairingChoice A ι E) (hβ : ∀ v, χ.β v = 0) :
    ShaPairingChoice.value A ι Ev hEv e inv χ =
      ∑ v, inv v (cochainClass (Ev v) (hEv v) 2 fun g => -e v (χ.γ fun i => ι v (g i))) := by
  unfold ShaPairingChoice.value
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 2
  funext g
  have h0 : ∀ X, e v (LinearMap.applyₗ (R := k) (M := A) (M₂ := E) 0 X) = 0 := fun X =>
    (congrArg (e v) (LinearMap.congr_fun
      (map_zero (LinearMap.applyₗ (R := k) (M := A) (M₂ := E))) X)).trans (map_zero _)
  simp only [groupCohomology.cochainCup, hβ, Pi.zero_apply, map_sub]
  erw [h0, zero_sub]

omit [IsTopologicalGroup G] [IsTopologicalAddGroup A] [ContinuousConstSMul k A] in
/-- With `S = ∅` the pairing is `0` (empty sum). -/
theorem value_of_isEmpty [IsEmpty V] (χ : ShaPairingChoice A ι E) :
    ShaPairingChoice.value A ι Ev hEv e inv χ = 0 := by
  simp [ShaPairingChoice.value]

omit [IsTopologicalGroup G] [IsTopologicalAddGroup A] [ContinuousConstSMul k A] in
/-- The explicit pairing is the sum of the local invariants of honest classes: when every
`e_v : E → E_v` is `G_v`-equivariant and every `c_v = e_v ∘ (β_v ∪ α'_v − γ_v)` is continuous,
`c_v` is a continuous `2`-cocycle `z_v` and `⟨a,a'⟩ = Σ_v inv_v [z_v]`. -/
theorem exists_value_eq_sum_homologyπ (χ : ShaPairingChoice A ι E)
    (he : ∀ v (h : Gv v) (x : E), e v (E.ρ (ι v h) x) = (Ev v).ρ h (e v x))
    (hc : ∀ v, Continuous fun g : Fin 2 → Gv v => e v
      (groupCohomology.cochainCup (N := Rep.res (ι v).toMonoidHom ((Rep.ihom A).obj E))
        LinearMap.applyₗ (χ.β v) (fun h => χ.α' fun i => ι v (h i)) g -
        χ.γ fun i => ι v (g i))) :
    ∃ z : ∀ v, (inhomogeneousCochains (Ev v) (hEv v)).cycles 2,
      (∀ v, DFunLike.coe (F := C(Fin 2 → Gv v, Ev v))
          (((inhomogeneousCochains (Ev v) (hEv v)).iCycles 2).hom (z v)) = fun g => e v
        (groupCohomology.cochainCup (N := Rep.res (ι v).toMonoidHom ((Rep.ihom A).obj E))
          LinearMap.applyₗ (χ.β v) (fun h => χ.α' fun i => ι v (h i)) g -
          χ.γ fun i => ι v (g i))) ∧
      ShaPairingChoice.value A ι Ev hEv e inv χ =
        ∑ v, inv v (((inhomogeneousCochains (Ev v) (hEv v)).homologyπ 2).hom (z v)) := by
  choose z hz using fun v => exists_iCycles_eq (Ev v) (hEv v) 2 ⟨_, hc v⟩
    (d_cochainCup_sub_eq_zero A ι Ev e χ v (he v))
  refine ⟨z, hz, Finset.sum_congr rfl fun v _ => ?_⟩
  rw [← cochainClass_iCycles, hz v]
  rfl

omit [IsTopologicalGroup G] [IsTopologicalAddGroup A] [ContinuousConstSMul k A] in
/-- **The pairing does not depend on `γ`.**  If the invariants of every class of `H²(G_S, E)` add
up to zero over the places of `S`, two choices that differ only in `γ` have the same value. -/
theorem value_eq_of_sum_inv_eq_zero [IsTopologicalAddGroup E] {χ χ' : ShaPairingChoice A ι E}
    (hα : χ.α = χ'.α) (hα' : χ.α' = χ'.α') (hβ : χ.β = χ'.β)
    (he : ∀ v (h : Gv v) (x : E), e v (E.ρ (ι v h) x) = (Ev v).ρ h (e v x))
    (hc : ∀ v, Continuous fun g : Fin 2 → Gv v => e v
      (groupCohomology.cochainCup (N := Rep.res (ι v).toMonoidHom ((Rep.ihom A).obj E))
        LinearMap.applyₗ (χ.β v) (fun h => χ.α' fun i => ι v (h i)) g -
        χ.γ fun i => ι v (g i)))
    (hc' : ∀ v, Continuous fun g : Fin 2 → Gv v => e v
      (groupCohomology.cochainCup (N := Rep.res (ι v).toMonoidHom ((Rep.ihom A).obj E))
        LinearMap.applyₗ (χ'.β v) (fun h => χ'.α' fun i => ι v (h i)) g -
        χ'.γ fun i => ι v (g i)))
    (hinv : ∀ z : (Fin 2 → G) → E, Continuous z → (_root_.inhomogeneousCochains.d E 2).hom z = 0 →
      ∑ v, inv v (cochainClass (Ev v) (hEv v) 2 fun g => e v (z fun i => ι v (g i))) = 0) :
    ShaPairingChoice.value A ι Ev hEv e inv χ = ShaPairingChoice.value A ι Ev hEv e inv χ' := by
  have h := hinv (χ'.γ - χ.γ) (χ'.continuous_γ.sub χ.continuous_γ) (by
    rw [map_sub, χ.hγ, χ'.hγ, hα, hα', sub_self])
  rw [← sub_eq_zero, ← h]
  unfold ShaPairingChoice.value
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← map_sub, ← cochainClass_sub (Ev v) (hEv v) 2 (hc v) (hc' v)
    (d_cochainCup_sub_eq_zero A ι Ev e χ v (he v)) (d_cochainCup_sub_eq_zero A ι Ev e χ' v (he v))]
  congr 2
  funext g
  rw [Pi.sub_apply, ← map_sub, hβ, hα']
  congr 1
  exact sub_sub_sub_cancel_left _ _ _

end ShaPairing

section Haar

variable [∀ v, TopologicalSpace (localCohomology A hA ι v 1)]
  [∀ w, TopologicalSpace (archLocalCohomology A κ w 1)]
  [IsTopologicalAddGroup (RestrictedProductCohomology A hA ι I κ 1)]
  [MeasurableSpace (RestrictedProductCohomology A hA ι I κ 1)]
  [BorelSpace (RestrictedProductCohomology A hA ι I κ 1)]

omit [IsTopologicalGroup G] in
/-- The compact open subgroup `∏_v H^1_un(K_v,M) × {0}` has measure `1`. -/
theorem haarMeasure_unramified
    (K₀ : TopologicalSpace.PositiveCompacts (RestrictedProductCohomology A hA ι I κ 1))
    (hK₀ : (K₀ : Set (RestrictedProductCohomology A hA ι I κ 1)) =
      {x | (∀ v, x.1 v ∈ unramifiedCohomology A hA ι I v 1) ∧ x.2 = 0}) :
    haarMeasure A hA ι I κ K₀ hK₀
      {x | (∀ v, x.1 v ∈ unramifiedCohomology A hA ι I v 1) ∧ x.2 = 0} = 1 := by
  rw [← hK₀]
  exact Measure.addHaarMeasure_self

omit [IsTopologicalGroup G] in
/-- The normalised measure is a Haar measure (translation invariant, finite on compacts, positive
on opens). -/
theorem isAddHaarMeasure_haarMeasure
    (K₀ : TopologicalSpace.PositiveCompacts (RestrictedProductCohomology A hA ι I κ 1))
    (hK₀ : (K₀ : Set (RestrictedProductCohomology A hA ι I κ 1)) =
      {x | (∀ v, x.1 v ∈ unramifiedCohomology A hA ι I v 1) ∧ x.2 = 0}) :
    (haarMeasure A hA ι I κ K₀ hK₀).IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_addHaarMeasure K₀

end Haar

end ContinuousCohomology

namespace NumberField

variable (K : Type u) [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

attribute [-instance] AddCommGroup.toIntModule in
/-- `G_S` acts on `M^D = Hom(M, E_S)` by `(σf)(m) = σ f(σ⁻¹ m)` (not trivially). -/
theorem sUnitDual_ρ_apply (M : Rep.{u} ℤ (GaloisGroupRamifiedIn K S))
    (σ : GaloisGroupRamifiedIn K S) (f : M →ₗ[ℤ] sUnitsRep K S) (m : M) :
    (show M →ₗ[ℤ] sUnitsRep K S from (sUnitDual K S M).ρ σ f) m =
      (sUnitsRep K S).ρ σ (f (M.ρ σ⁻¹ m)) :=
  rfl

attribute [-instance] AddCommGroup.toIntModule in
/-- The dual of the zero module is zero. -/
theorem subsingleton_sUnitDual (M : Rep.{u} ℤ (GaloisGroupRamifiedIn K S)) [Subsingleton M] :
    Subsingleton (sUnitDual K S M) :=
  ⟨fun f g => LinearMap.ext fun m => by
    rw [Subsingleton.elim m 0]
    exact (map_zero (show M →ₗ[ℤ] sUnitsRep K S from f)).trans
      (map_zero (show M →ₗ[ℤ] sUnitsRep K S from g)).symm⟩

attribute [-instance] AddCommGroup.toIntModule in
/-- `(M^D)^{G_S}` is the `G_S`-equivariant maps: `f ∈ M^D` is invariant iff
`f(σ m) = σ f(m)` for all `σ`, `m`. -/
theorem mem_invariants_sUnitDual_iff (M : Rep.{u} ℤ (GaloisGroupRamifiedIn K S))
    (f : M →ₗ[ℤ] sUnitsRep K S) :
    (show sUnitDual K S M from f) ∈ (sUnitDual K S M).ρ.invariants ↔
      ∀ σ m, f (M.ρ σ m) = (sUnitsRep K S).ρ σ (f m) := by
  rw [Representation.mem_invariants]
  constructor
  · intro h σ m
    have h1 := LinearMap.congr_fun (h σ) (M.ρ σ m)
    rw [sUnitDual_ρ_apply, Representation.inv_self_apply] at h1
    exact h1.symm
  · intro h σ
    refine LinearMap.ext fun m => ?_
    rw [sUnitDual_ρ_apply, h, Representation.self_inv_apply]

end NumberField

namespace ContinuousCohomology

namespace ShaPairingPrep

/-- `G_S = ℤ²`, written multiplicatively. -/
abbrev GS : Type := Multiplicative (ℤ × ℤ)

/-- The decomposition group `G_v = ℤ`, written multiplicatively. -/
abbrev Gv : Type := Multiplicative ℤ

instance : TopologicalSpace GS := ⊥
instance : DiscreteTopology GS := ⟨rfl⟩
instance : IsTopologicalGroup GS := { }
instance : TopologicalSpace Gv := ⊥
instance : DiscreteTopology Gv := ⟨rfl⟩
instance : IsTopologicalGroup Gv := { }

/-- `M = ℤ/2` with trivial `G_S`-action. -/
abbrev M : Rep ℤ GS := Rep.trivial ℤ GS (ZMod 2)

/-- `E = ℤ/2` with trivial `G_S`-action. -/
abbrev E : Rep ℤ GS := Rep.trivial ℤ GS (ZMod 2)

instance : TopologicalSpace M := ⊥
instance : DiscreteTopology M := ⟨rfl⟩
instance : IsTopologicalAddGroup M := { }
instance : ContinuousConstSMul ℤ M := ⟨fun _ => continuous_of_discreteTopology⟩

/-- `M^D = Hom(ℤ/2, ℤ/2)` carries the discrete topology, as in the source. -/
instance : TopologicalSpace ((Rep.ihom M).obj E) := ⊥
instance : DiscreteTopology ((Rep.ihom M).obj E) := ⟨rfl⟩

/-- The embedding `G_v = ℤ → ℤ² = G_S`, `n ↦ (0, n)`. -/
def ι : Unit → (Gv →ₜ* GS) := fun _ =>
  { toMonoidHom := AddMonoidHom.toMultiplicative (AddMonoidHom.inr ℤ ℤ)
    continuous_toFun := continuous_of_discreteTopology }

/-- The first coordinate mod `2`. -/
def x (g : GS) : ZMod 2 := ((Multiplicative.toAdd g).1 : ZMod 2)

/-- The second coordinate mod `2`. -/
def y (g : GS) : ZMod 2 := ((Multiplicative.toAdd g).2 : ZMod 2)

/-- `q(a,b) = a(a-1)/2` mod `2`. -/
def q (g : GS) : ZMod 2 :=
  (((Multiplicative.toAdd g).1 * ((Multiplicative.toAdd g).1 - 1) / 2 : ℤ) : ZMod 2)

/-- Multiplication by `c` on `ℤ/2`, an element of `M^D = Hom(ℤ/2, ℤ/2)`. -/
def mulBy : ZMod 2 →+ (Rep.ihom M).obj E where
  toFun c := LinearMap.mulLeft ℤ c
  map_zero' := LinearMap.ext fun a => zero_mul a
  map_add' c d := LinearMap.ext fun a => add_mul c d a

/-- The `2`-cocycle `x ∪ y` with values in `M^D`. -/
def α' (g : Fin 2 → GS) : (Rep.ihom M).obj E := mulBy (x (g 0) * y (g 1))

/-- The primitive `γ = -(q ∪ y)` of `x ∪ (x ∪ y)`. -/
def γ (g : Fin 2 → GS) : E := -(q (g 0) * y (g 1))

theorem x_mul (g h : GS) : x (g * h) = x g + x h := by
  simp [x]

theorem y_mul (g h : GS) : y (g * h) = y g + y h := by
  simp [y]

theorem x_ι (n : Gv) : x (ι () n) = 0 := by
  have h : (Multiplicative.toAdd (ι () n)).1 = 0 := rfl
  simp [x, h]

theorem q_mul (g h : GS) : q (g * h) = q g + q h + x g * x h := by
  have half : ∀ (a : ℤ) {m : ℤ}, a * (a - 1) = m + m → a * (a - 1) / 2 = m := by
    intro a m hm
    rw [hm, ← two_mul, Int.mul_ediv_cancel_left _ two_ne_zero]
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self (Multiplicative.toAdd g).1
  obtain ⟨n, hn⟩ := Int.even_mul_pred_self (Multiplicative.toAdd h).1
  have key : ((Multiplicative.toAdd (g * h)).1) * ((Multiplicative.toAdd (g * h)).1 - 1) =
      (m + n + (Multiplicative.toAdd g).1 * (Multiplicative.toAdd h).1) +
        (m + n + (Multiplicative.toAdd g).1 * (Multiplicative.toAdd h).1) := by
    simp only [toAdd_mul, Prod.fst_add]
    linear_combination hm + hn
  simp only [q, x]
  rw [half _ key, half _ hm, half _ hn]
  push_cast
  ring

theorem ρ_mulBy (h : GS) (c : ZMod 2) :
    ((Rep.ihom M).obj E).ρ h (mulBy c) = mulBy c :=
  rfl

theorem mulBy_zero : mulBy 0 = 0 :=
  map_zero mulBy

end ShaPairingPrep

open ShaPairingPrep

/-- `d γ = x ∪ (x ∪ y)` for the module's explicit cochain cup product. -/
theorem ShaPairingPrep.d_γ (g : Fin 3 → GS) :
    (_root_.inhomogeneousCochains.d E 2).hom γ g =
      groupCohomology.cochainCup LinearMap.applyₗ (fun h : Fin 1 → GS => (x (h 0) : M)) α' g := by
  simp [_root_.inhomogeneousCochains.d_hom_apply, Fin.sum_univ_three,
    groupCohomology.cochainCup, γ, α', Fin.contractNth]
  change _ = x (g 1) * y (g 2) * x (g 0)
  rw [q_mul, y_mul]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (q (g 1) * y (g 2) + q (g 0) * y (g 2) + q (g 0) * y (g 1)) * h2

/-- A non-degenerate inhabitant of `ShaPairingChoice`: over `G_S = ℤ²` with one place whose
decomposition group is `0 × ℤ`, `α = x`, `α' = x ∪ y`, `β_v = 0`, `β'_v = 0` (both cocycles
vanish on `0 × ℤ`), `γ = -(q ∪ y)`; the class `[α] ≠ 0`.
Catalogue: nt-con-explicit-cochain-description-of-the-duality-pairing-between. -/
def shaPairingChoice_prepWitness : ShaPairingChoice M ι E where
  α h := (x (h 0) : M)
  α' := α'
  β _ := 0
  β' _ := 0
  γ := γ
  continuous_α := continuous_of_discreteTopology
  continuous_α' := continuous_of_discreteTopology
  continuous_β _ := continuous_of_discreteTopology
  continuous_β' _ := continuous_of_discreteTopology
  continuous_γ := continuous_of_discreteTopology
  hα := funext fun g => by
    show (_root_.inhomogeneousCochains.d M 1).hom (fun h : Fin 1 → GS => (x (h 0) : M)) g = 0
    simp [_root_.inhomogeneousCochains.d_hom_apply, Fin.sum_univ_two, Fin.contractNth]
    rw [x_mul]
    have h2 : (2 : ZMod 2) = 0 := rfl
    linear_combination (x (g 0) + x (g 1)) * h2
  hα' := funext fun g => by
    show (_root_.inhomogeneousCochains.d ((Rep.ihom M).obj E) 2).hom α' g = 0
    simp only [_root_.inhomogeneousCochains.d_hom_apply, α', ρ_mulBy]
    simp [Fin.sum_univ_three, Fin.contractNth]
    erw [one_smul, one_smul, one_smul]
    simp only [← map_neg, ← map_add]
    rw [← map_zero mulBy]
    congr 1
    rw [x_mul, y_mul]
    ring
  hβ v := by
    rw [map_zero]
    funext g
    exact (x_ι _).symm
  hβ' v := by
    rw [map_zero]
    funext g
    show 0 = mulBy (x (ι v (g 0)) * y (ι v (g 1)))
    rw [x_ι, zero_mul, mulBy_zero]
  hγ := funext ShaPairingPrep.d_γ

/-- The witness is not degenerate: its cocycle `α = x` is not the coboundary of any `0`-cochain,
so `a = [α] ≠ 0` in `H¹`.
Catalogue: nt-con-explicit-cochain-description-of-the-duality-pairing-between. -/
theorem shaPairingChoice_prepWitness_α_not_coboundary (b : (Fin 0 → GS) → M) :
    (_root_.inhomogeneousCochains.d M 0).hom b ≠ shaPairingChoice_prepWitness.α := by
  intro h
  have h1 := congrFun h fun _ => Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))
  have hb : ∀ c : Fin 0 → GS, b c = b Fin.elim0 := fun c => congrArg b (Subsingleton.elim _ _)
  simp [_root_.inhomogeneousCochains.d_hom_apply, shaPairingChoice_prepWitness, x, hb] at h1
  have hz : ∀ z : ZMod 2, z + z = 0 := by
    intro z
    fin_cases z <;> rfl
  exact zero_ne_one ((hz _).symm.trans h1)

namespace OmittedPlace

/-- The group of order two. -/
abbrev P : Type := Multiplicative (ZMod 2)

/-- `ℤ/2` with the trivial action of the group of order two. -/
abbrev E : Rep (ZMod 2) P := Rep.trivial (ZMod 2) P (ZMod 2)

local instance : TopologicalSpace P := ⊥
local instance : DiscreteTopology P := ⟨rfl⟩
local instance : IsTopologicalGroup P := { }
local instance : TopologicalSpace E := ⊥
local instance : DiscreteTopology E := ⟨rfl⟩
local instance : IsTopologicalAddGroup E := { }
local instance : ContinuousConstSMul (ZMod 2) E := ⟨fun _ => continuous_of_discreteTopology⟩
local instance : TopologicalSpace ((Rep.ihom E).obj E) := ⊥
local instance : DiscreteTopology ((Rep.ihom E).obj E) := ⟨rfl⟩

theorem continuous_ρ : Continuous fun p : P × E => E.ρ p.1 p.2 := continuous_of_discreteTopology

/-- The cup square of the identity `P → ℤ/2`: the cocycle `(g, h) ↦ g h`. -/
def c (g : Fin 2 → P) : E := (Multiplicative.toAdd (g 0) * Multiplicative.toAdd (g 1) : ZMod 2)

theorem d_c : (_root_.inhomogeneousCochains.d E 2).hom c = 0 := by
  funext g
  simp [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_three, c, Fin.contractNth]
  change _ = (0 : ZMod 2)
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (Multiplicative.toAdd (g 1) * Multiplicative.toAdd (g 2) +
    Multiplicative.toAdd (g 0) * Multiplicative.toAdd (g 2) +
    Multiplicative.toAdd (g 0) * Multiplicative.toAdd (g 1)) * h2

theorem cochainClass_c_ne_zero : cochainClass E continuous_ρ 2 c ≠ 0 := by
  intro h
  obtain ⟨b, hb⟩ := exists_d_eq_of_cochainClass_eq_zero E continuous_ρ 1
    continuous_of_discreteTopology d_c h
  have hf : ∀ g : Fin 1 → P, b g = b fun _ => g 0 := fun g => congrArg b (funext fun i => by
    rw [Subsingleton.elim i 0])
  have key (p : P) : b (fun _ => p) + (-b (fun _ => p * p) + b fun _ => p) =
      (Multiplicative.toAdd p * Multiplicative.toAdd p : ZMod 2) := by
    have h := congrFun hb fun _ => p
    simp only [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      hf (Fin.contractNth _ _ _)] at h
    simpa [Fin.contractNth, c] using h
  have h0 := key 1
  have h1 := key (Multiplicative.ofAdd 1)
  have e : (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : P) = 1 := rfl
  rw [e] at h1
  rw [mul_one] at h0
  generalize (b fun _ => (1 : P)) = x at h0 h1
  generalize (b fun _ => (Multiplicative.ofAdd 1 : P)) = y at h1
  revert x y
  change ∀ x : ZMod 2, x + (-x + x) = 0 * 0 → ∀ y : ZMod 2, y + (-x + y) = 1 * 1 → False
  decide

/-- The choice of the cocycles `0`, the primitives `0` and a cocycle `γ`, for places which all have
the whole group as decomposition group. -/
def choice (V : Type) (γ : (Fin 2 → P) → E)
    (hγ : (_root_.inhomogeneousCochains.d E 2).hom γ = 0) :
    ShaPairingChoice E (fun _ : V => ContinuousMonoidHom.id P) E where
  α := 0
  α' := 0
  β _ := 0
  β' _ := 0
  γ := γ
  continuous_α := continuous_of_discreteTopology
  continuous_α' := continuous_of_discreteTopology
  continuous_β _ := continuous_of_discreteTopology
  continuous_β' _ := continuous_of_discreteTopology
  continuous_γ := continuous_of_discreteTopology
  hα := map_zero _
  hα' := map_zero _
  hβ _ := map_zero _
  hβ' _ := map_zero _
  hγ := hγ.trans (funext fun _ => (map_zero _).symm)

/-- **No place may be left out of the sum.**  Let two places have the group of order two as
decomposition group and one invariant map `inv`, not zero on the square of the identity class.  The
invariants of every global class add up to zero over the two places; but over one of them alone the
sum has different values for two choices that differ only in `γ`. -/
theorem exists_value_ne_of_omitted_place :
    ∃ inv : inhomogeneousCohomology E continuous_ρ 2 →ₗ[ZMod 2] ZMod 2,
      (∀ z : (Fin 2 → P) → E, ∑ _v : Bool, inv (cochainClass E continuous_ρ 2 z) = 0) ∧
      ∃ χ χ' : ShaPairingChoice E (fun _ : Unit => ContinuousMonoidHom.id P) E,
        χ.α = χ'.α ∧ χ.α' = χ'.α' ∧ χ.β = χ'.β ∧
        ShaPairingChoice.value E (fun _ : Unit => ContinuousMonoidHom.id P) (fun _ => E)
            (fun _ => continuous_ρ) (fun _ => LinearMap.id) (fun _ => inv) χ ≠
          ShaPairingChoice.value E (fun _ : Unit => ContinuousMonoidHom.id P) (fun _ => E)
            (fun _ => continuous_ρ) (fun _ => LinearMap.id) (fun _ => inv) χ' := by
  obtain ⟨inv, hinv⟩ : ∃ inv : inhomogeneousCohomology E continuous_ρ 2 →ₗ[ZMod 2] ZMod 2,
      inv (cochainClass E continuous_ρ 2 c) ≠ 0 := by
    by_contra! h
    exact cochainClass_c_ne_zero ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).1 h)
  refine ⟨inv, fun z => ?_, choice Unit c d_c, choice Unit 0 (map_zero _), rfl, rfl, rfl, ?_⟩
  · have h : ∀ a : ZMod 2, ∑ _v : Bool, a = 0 := by decide
    exact h _
  · rw [value_of_β_eq_zero _ _ _ _ _ _ _ fun _ => rfl,
      value_of_β_eq_zero _ _ _ _ _ _ _ fun _ => rfl, Fintype.sum_unique, Fintype.sum_unique]
    have h0 : cochainClass E continuous_ρ 2 0 = 0 := by
      have h := cochainClass_sub E continuous_ρ 2 (c := 0) (c' := 0) continuous_of_discreteTopology
        continuous_of_discreteTopology (map_zero _) (map_zero _)
      rwa [sub_self, sub_self] at h
    have h1 : (fun g : Fin 2 → P => -c g) = c := funext fun g => ZMod.neg_eq_self_mod_two _
    have h2 : (fun _ : Fin 2 → P => -(0 : E)) = 0 := funext fun g => neg_zero
    intro h
    refine hinv ?_
    have h3 : inv (cochainClass E continuous_ρ 2 fun g => -c g) =
      inv (cochainClass E continuous_ρ 2 fun _ => -(0 : E)) := h
    rw [h1, h2, h0, map_zero] at h3
    exact h3

end OmittedPlace

end ContinuousCohomology
