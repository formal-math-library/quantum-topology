import Canon.AlgebraicGeometry.GromovWitten.StableMap
import Canon.ClassicalLanglands.ChernClass.CocycleLine
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DegreeZero
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Proper
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.CechCount

/-!
# Functions on the overlap of two opens that cover a curve of genus zero

If the first cohomology of a quasi-coherent module vanishes, each cocycle of a finite affine cover
is a coboundary, so each section over the overlap of two opens that cover the scheme is a difference
of sections over them. This holds for the functions on the domain of a stable map of genus zero.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_res_sub_res_eq`: cocycles are coboundaries.
* `AlgebraicGeometry.Scheme.Modules.exists_res_sub_eq`: two opens.
* `StatementNotions.GromovWitten.IsStableMap.exists_sub_eq`: stable maps of genus zero.
-/

universe w w' u

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (M : X.Modules)

section Cover

variable {ι : Type} [LinearOrder ι] [Fintype ι] {U : ι → X.Opens}

/-- The sections of the differential of a cochain, the sections of the cochain on the intersection
being given by a function of the subset. -/
theorem cechComponent_d_eq_sum {n : ℕ} (x : ↑(FinsetComplex.obj (cechModuleSystem f U M) n))
    {t : Finset ι} (ht : t.card = n + 2) (F : Finset ι → Γ(M, t.inf U))
    (hF : ∀ m (hm : m ∈ t), F (t.erase m) = M.res (Finset.inf_mono (Finset.erase_subset m t))
      (cechComponent f U M x ⟨t.erase m, by rw [Finset.card_erase_of_mem hm, ht]; rfl⟩)) :
    cechComponent f U M (FinsetComplex.d (cechModuleSystem f U M) n x) ⟨t, ht⟩ =
      ∑ m ∈ t, FinsetComplex.sign m t • F (t.erase m) := by
  rw [cechComponent_d, ← Finset.sum_attach t]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [hF m.1 m.2]

/-- The sections of the differential of a cochain of degree zero. -/
theorem cechComponent_d_zero {i j : ι} (hij : i < j)
    (x : ↑(FinsetComplex.obj (cechModuleSystem f U M) 0)) :
    cechComponent f U M (FinsetComplex.d (cechModuleSystem f U M) 0 x)
        ⟨{i, j}, Finset.card_pair hij.ne⟩ =
      M.res (by simp) (zeroCoord f U M j x) - M.res (by simp) (zeroCoord f U M i x) := by
  classical
  let F : Finset ι → Γ(M, ({i, j} : Finset ι).inf U) := fun u ↦
    if h : u.card = 0 + 1 ∧ ({i, j} : Finset ι).inf U ≤ u.inf U then
      M.res h.2 (cechComponent f U M x ⟨u, h.1⟩) else 0
  have hF : ∀ a, ∀ h : ({i, j} : Finset ι).inf U ≤ U a,
      F {a} = M.res h (zeroCoord f U M a x) := fun a h ↦ by
    simp only [F]
    rw [dif_pos ⟨Finset.card_singleton a, by simpa using h⟩, zeroCoord_eq, res_res]
  have e1 : ({i, j} : Finset ι).erase i = {j} := by simp [hij.ne]
  have e2 : ({i, j} : Finset ι).erase j = {i} := by
    rw [Finset.pair_comm]
    simp [hij.ne']
  have s1 : FinsetComplex.sign i ({i, j} : Finset ι) = 1 := by
    simp [FinsetComplex.sign, Finset.filter_insert, Finset.filter_singleton, lt_asymm hij]
  have s2 : FinsetComplex.sign j ({i, j} : Finset ι) = -1 := by
    simp [FinsetComplex.sign, Finset.filter_insert, Finset.filter_singleton, hij]
  rw [cechComponent_d_eq_sum f M x (Finset.card_pair hij.ne) F fun m hm ↦
    dif_pos ⟨by rw [Finset.card_erase_of_mem hm, Finset.card_pair hij.ne],
      Finset.inf_mono (Finset.erase_subset m _)⟩,
    Finset.sum_pair hij.ne, e1, e2, s1, s2, one_smul, neg_one_zsmul, ← sub_eq_add_neg,
    hF j (by simp), hF i (by simp)]

/-- The sections of the differential of a cochain of degree one. -/
theorem cechComponent_d_one {i j l : ι} (hij : i < j) (hjl : j < l)
    (x : ↑(FinsetComplex.obj (cechModuleSystem f U M) 1)) (c : ∀ i j, Γ(M, U i ⊓ U j))
    (hx : ∀ a b (h : a < b), cechComponent f U M x ⟨{a, b}, Finset.card_pair h.ne⟩ =
      M.res (by simp) (c a b)) (ht : ({i, j, l} : Finset ι).card = 1 + 2) :
    cechComponent f U M (FinsetComplex.d (cechModuleSystem f U M) 1 x) ⟨{i, j, l}, ht⟩ =
      M.res (le_inf (Finset.inf_le (by simp)) (Finset.inf_le (by simp))) (c j l) -
        M.res (le_inf (Finset.inf_le (by simp)) (Finset.inf_le (by simp))) (c i l) +
        M.res (le_inf (Finset.inf_le (by simp)) (Finset.inf_le (by simp))) (c i j) := by
  classical
  let F : Finset ι → Γ(M, ({i, j, l} : Finset ι).inf U) := fun u ↦
    if h : u.card = 1 + 1 ∧ ({i, j, l} : Finset ι).inf U ≤ u.inf U then
      M.res h.2 (cechComponent f U M x ⟨u, h.1⟩) else 0
  have hF : ∀ a b, a < b → ∀ h : ({i, j, l} : Finset ι).inf U ≤ U a ⊓ U b,
      F {a, b} = M.res h (c a b) := fun a b hab h ↦ by
    simp only [F]
    rw [dif_pos ⟨Finset.card_pair hab.ne, by simpa using h⟩, hx a b hab, res_res]
  have hil := hij.trans hjl
  have e1 : ({i, j, l} : Finset ι).erase i = {j, l} := by simp [hij.ne, hil.ne]
  have e2 : ({i, j, l} : Finset ι).erase j = {i, l} := by
    rw [Finset.insert_comm]
    simp [hij.ne', hjl.ne]
  have e3 : ({i, j, l} : Finset ι).erase l = {i, j} := by
    rw [Finset.pair_comm, Finset.insert_comm]
    simp [hil.ne', hjl.ne']
  have s1 : FinsetComplex.sign i ({i, j, l} : Finset ι) = 1 := by
    simp [FinsetComplex.sign, Finset.filter_insert, Finset.filter_singleton, lt_asymm hij,
      lt_asymm hil]
  have s2 : FinsetComplex.sign j ({i, j, l} : Finset ι) = -1 := by
    simp [FinsetComplex.sign, Finset.filter_insert, Finset.filter_singleton, hij, lt_asymm hjl]
  have s3 : FinsetComplex.sign l ({i, j, l} : Finset ι) = 1 := by
    simp [FinsetComplex.sign, Finset.filter_insert, Finset.filter_singleton, hil, hjl,
      Finset.card_pair hij.ne]
  rw [cechComponent_d_eq_sum f M x ht F fun m hm ↦
    dif_pos ⟨by rw [Finset.card_erase_of_mem hm, ht], Finset.inf_mono (Finset.erase_subset m _)⟩,
    Finset.sum_insert (by simp [hij.ne, hil.ne]), Finset.sum_pair hjl.ne, e1, e2, e3, s1, s2, s3,
    one_smul, neg_one_zsmul, one_smul,
    hF j l hjl (le_inf (Finset.inf_le (by simp)) (Finset.inf_le (by simp))),
    hF i l hil (le_inf (Finset.inf_le (by simp)) (Finset.inf_le (by simp))),
    hF i j hij (le_inf (Finset.inf_le (by simp)) (Finset.inf_le (by simp)))]
  abel

variable [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))] [X.IsSeparated]

/-- If the first cohomology vanishes, the cocycles of a finite affine cover are coboundaries. -/
theorem exists_res_sub_res_eq [M.IsQuasicoherent] [Subsingleton (cohomologyModule f M 1)]
    (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i)) (c : ∀ i j, Γ(M, U i ⊓ U j))
    (hc : ∀ i j l T (hi : T ≤ U i) (hj : T ≤ U j) (hl : T ≤ U l),
      M.res (le_inf hj hl) (c j l) - M.res (le_inf hi hl) (c i l) +
        M.res (le_inf hi hj) (c i j) = 0) :
    ∃ x : ∀ i, Γ(M, U i), ∀ i j, M.res inf_le_right (x j) - M.res inf_le_left (x i) = c i j := by
  classical
  have hpair : ∀ s : FinsetComplex.Simplex ι 1, ∃ a b, a < b ∧ s.1 = {a, b} := fun s ↦ by
    obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 s.2
    rcases lt_or_gt_of_ne hab with h | h
    exacts [⟨a, b, h, hs⟩, ⟨b, a, h, hs.trans (Finset.pair_comm a b)⟩]
  choose a b hab hs using hpair
  have hle : ∀ s : FinsetComplex.Simplex ι 1, s.1.inf U ≤ U (a s) ⊓ U (b s) := fun s ↦
    le_inf (Finset.inf_le (by simp [hs s])) (Finset.inf_le (by simp [hs s]))
  have hcongr : ∀ {T : X.Opens} {i i' j j' : ι} (hi : i = i') (hj : j = j')
      (h : T ≤ U i ⊓ U j), M.res h (c i j) = M.res (hi ▸ hj ▸ h) (c i' j') := by
    rintro T i _ j _ rfl rfl h
    rfl
  have hsub : ∀ {V W : X.Opens} (h : W ≤ V) (x y : Γ(M, V)),
      M.res h (x - y) = M.res h x - M.res h y := fun h ↦ map_sub (M.presheaf.map (homOfLE h).op).hom
  obtain ⟨y, hy⟩ := GradedCech.exists_obj (G := cechModuleSystem f U M) (n := 1)
    fun s ↦ (cechTermEquiv f U M s.1).symm (M.res (hle s) (c (a s) (b s)))
  have hy' : ∀ i j (h : i < j), cechComponent f U M y ⟨{i, j}, Finset.card_pair h.ne⟩ =
      M.res (by simp) (c i j) := fun i j h ↦ by
    rw [cechComponent, hy, AddEquiv.apply_symm_apply]
    have hs' := congrArg (SetLike.coe : Finset ι → Set ι) (hs ⟨{i, j}, Finset.card_pair h.ne⟩)
    rw [Finset.coe_pair, Finset.coe_pair] at hs'
    rcases Set.pair_eq_pair_iff.1 hs' with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact hcongr hi.symm hj.symm _
    · exact absurd (hab ⟨{i, j}, Finset.card_pair h.ne⟩) (hi ▸ hj ▸ h.asymm)
  have hdy : FinsetComplex.d (cechModuleSystem f U M) 1 y = 0 := cechObj_ext f U fun s ↦ by
    obtain ⟨t, ht⟩ := s
    obtain ⟨i, j, l, hij, hjl, rfl⟩ : ∃ i j l, i < j ∧ j < l ∧ t = {i, j, l} := by
      let e := t.orderEmbOfFin ht
      refine ⟨e 0, e 1, e 2, e.strictMono (by decide), e.strictMono (by decide), ?_⟩
      refine Finset.ext fun z ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨m, rfl⟩ := (Finset.range_orderEmbOfFin t ht).ge h
        fin_cases m <;> simp [e]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem t ht _
    rw [cechComponent_d_one f M hij hjl y c hy' ht, hc i j l _ (Finset.inf_le (by simp))
      (Finset.inf_le (by simp)) (Finset.inf_le (by simp)), cechComponent, map_zero, map_zero]
  have hex : ((FinsetComplex.complex (cechModuleSystem f U M)).sc' 0 1 2).Exact :=
    (ShortComplex.exact_iff_isZero_homology _).2 (.of_iso (ModuleCat.isZero_of_subsingleton _)
      (cohomologyOneIsoCech f U hU haff M).symm)
  obtain ⟨x, hx⟩ : ∃ x : ↑(FinsetComplex.obj (cechModuleSystem f U M) 0),
      FinsetComplex.d (cechModuleSystem f U M) 0 x = y := by
    rw [← FinsetComplex.complex_d]
    refine (ShortComplex.moduleCat_exact_iff _).1 hex y ?_
    show (FinsetComplex.complex (cechModuleSystem f U M)).d 1 2 y = 0
    rw [FinsetComplex.complex_d]
    exact hdy
  have key : ∀ i j, i < j → M.res inf_le_right (zeroCoord f U M j x) -
      M.res inf_le_left (zeroCoord f U M i x) = c i j := fun i j h ↦ by
    have h1 := (cechComponent_d_zero f M h x).symm.trans
      ((congrArg (cechComponent f U M · _) hx).trans (hy' i j h))
    have h2 := congrArg (M.res (by simp : U i ⊓ U j ≤ ({i, j} : Finset ι).inf U)) h1
    rw [hsub, res_res, res_res, res_res, res_self] at h2
    exact h2
  have hzero : ∀ i T (h : T ≤ U i), M.res (le_inf h h) (c i i) = 0 := fun i T h ↦ by
    have := hc i i i T h h h
    rwa [sub_self, zero_add] at this
  refine ⟨fun i ↦ zeroCoord f U M i x, fun i j ↦ ?_⟩
  rcases lt_trichotomy i j with h | rfl | h
  · exact key i j h
  · have := hzero i _ (inf_le_left : U i ⊓ U i ≤ U i)
    rw [res_self] at this
    rw [this, sub_self]
  · have h1 := congrArg (M.res (le_inf inf_le_right inf_le_left : U i ⊓ U j ≤ U j ⊓ U i))
      (key j i h)
    have h2 := hc i j i _ (inf_le_left : U i ⊓ U j ≤ U i) inf_le_right inf_le_left
    rw [hzero i _ inf_le_left, sub_zero, res_self, ← h1, hsub, res_res, res_res, add_comm,
      ← eq_neg_iff_add_eq_zero, neg_sub] at h2
    exact h2.symm

end Cover

/-- Sections over a cover that agree on overlaps come from a section. -/
theorem exists_res_eq {ι : Type} {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤) {V : X.Opens}
    (a : ∀ i, Γ(M, U i ⊓ V)) (ha : ∀ i j T (h : T ≤ U i ⊓ V) (h' : T ≤ U j ⊓ V),
      M.res h (a i) = M.res h' (a j)) :
    ∃ z : Γ(M, V), ∀ i, M.res inf_le_right z = a i := by
  obtain ⟨z, hz, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨M.presheaf, M.isSheaf⟩
    (fun i ↦ U i ⊓ V) V (fun i ↦ homOfLE inf_le_right)
    (by rw [← iSup_inf_eq, hU, top_inf_eq]) a fun i j ↦ ha i j _ inf_le_left inf_le_right
  exact ⟨z, hz⟩

variable [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))] [X.IsSeparated]

/-- If the first cohomology vanishes, a section over the overlap of two opens that cover the scheme
is a difference of sections over them. -/
theorem exists_res_sub_eq [CompactSpace X] [M.IsQuasicoherent]
    [Subsingleton (cohomologyModule f M 1)] {V W : X.Opens} (hVW : V ⊔ W = ⊤) (s : Γ(M, V ⊓ W)) :
    ∃ (a : Γ(M, V)) (b : Γ(M, W)), M.res inf_le_left a - M.res inf_le_right b = s := by
  classical
  have hT : ∀ x : X, ∃ T : X.Opens, IsAffineOpen T ∧ x ∈ T ∧ (T ≤ V ∨ T ≤ W) := fun x ↦ by
    rcases hVW.ge (show x ∈ (⊤ : X.Opens) from trivial) with hx | hx
    · obtain ⟨T, hT, hxT, h⟩ := exists_isAffineOpen_mem_and_subset hx
      exact ⟨T, hT, hxT, .inl h⟩
    · obtain ⟨T, hT, hxT, h⟩ := exists_isAffineOpen_mem_and_subset hx
      exact ⟨T, hT, hxT, .inr h⟩
  choose T hT hxT hTVW using hT
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ (T x : Set X))
    fun x ↦ (T x).2.mem_nhds (hxT x)
  let U : Fin t.card → X.Opens := fun i ↦ T (t.equivFin.symm i)
  have hU : ⨆ i, U i = ⊤ := top_le_iff.1 fun x _ ↦ by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_univ x))
    exact Opens.mem_iSup.2 ⟨t.equivFin ⟨y, hy⟩, by simpa [U] using hxy⟩
  have hUVW : ∀ i, U i ≤ V ∨ U i ≤ W := fun i ↦ hTVW _
  have haff : ∀ i, IsAffineOpen (U i) := fun i ↦ hT _
  -- the section, or zero where it is not defined
  let σ : ∀ T : X.Opens, Γ(M, T) := fun T ↦ if h : T ≤ V ⊓ W then M.res h s else 0
  have hσ : ∀ (n : ℤ) {T T' : X.Opens} (h : T' ≤ T), (n ≠ 0 → T ≤ V ⊓ W) →
      M.res h (n • σ T) = n • σ T' := fun n T T' h hT ↦ by
    refine (map_zsmul (M.presheaf.map (homOfLE h).op).hom n (σ T)).trans ?_
    rcases eq_or_ne n 0 with rfl | hn
    · rw [zero_smul, zero_smul]
    · simp only [σ]
      rw [dif_pos (hT hn), dif_pos (h.trans (hT hn))]
      exact congrArg (n • ·) (res_res _ _ _)
  have hsub : ∀ {T T' : X.Opens} (h : T' ≤ T) (x y : Γ(M, T)),
      M.res h (x - y) = M.res h x - M.res h y := fun h ↦ map_sub (M.presheaf.map (homOfLE h).op).hom
  have hχ : ∀ i, ∃ n : ℤ, n = 1 ∧ U i ≤ V ∨ n = 0 ∧ U i ≤ W := fun i ↦
    (hUVW i).elim (fun h ↦ ⟨1, .inl ⟨rfl, h⟩⟩) fun h ↦ ⟨0, .inr ⟨rfl, h⟩⟩
  choose χ hχ using hχ
  have hij : ∀ i j, χ j - χ i ≠ 0 → U i ⊓ U j ≤ V ⊓ W := fun i j h ↦ by
    rcases hχ i with ⟨hi, hi'⟩ | ⟨hi, hi'⟩ <;> rcases hχ j with ⟨hj, hj'⟩ | ⟨hj, hj'⟩
    · exact absurd (by rw [hi, hj, sub_self]) h
    · exact inf_le_inf hi' hj'
    · exact (inf_le_inf hi' hj').trans_eq (inf_comm _ _)
    · exact absurd (by rw [hi, hj, sub_self]) h
  have hV : ∀ i, χ i - 1 ≠ 0 → U i ⊓ V ≤ V ⊓ W := fun i h ↦ by
    rcases hχ i with ⟨hi, hi'⟩ | ⟨hi, hi'⟩
    · exact absurd (by rw [hi, sub_self]) h
    · exact (inf_le_inf_right V hi').trans_eq (inf_comm _ _)
  have hW : ∀ i, χ i ≠ 0 → U i ⊓ W ≤ V ⊓ W := fun i h ↦
    (hχ i).elim (fun hi ↦ inf_le_inf_right W hi.2) fun hi ↦ absurd hi.1 h
  obtain ⟨x, hx⟩ := exists_res_sub_res_eq f M hU haff (fun i j ↦ (χ j - χ i) • σ (U i ⊓ U j))
    fun i j l T hi hj hl ↦ by
      rw [hσ _ _ (hij j l), hσ _ _ (hij i l), hσ _ _ (hij i j), ← sub_smul, ← add_smul]
      convert zero_smul ℤ (σ T)
      ring
  have hx' : ∀ i j T (hi : T ≤ U i) (hj : T ≤ U j),
      M.res hj (x j) - M.res hi (x i) = (χ j - χ i) • σ T := fun i j T hi hj ↦ by
    have h := congrArg (M.res (le_inf hi hj)) (hx i j)
    rwa [hσ _ _ (hij i j), hsub, res_res, res_res] at h
  obtain ⟨a, ha⟩ := exists_res_eq M hU (V := V)
    (fun i ↦ M.res inf_le_left (x i) - (χ i - 1) • σ (U i ⊓ V)) fun i j T h h' ↦ by
      rw [hsub, hsub, hσ _ _ (hV i), hσ _ _ (hV j), res_res, res_res]
      have h1 := hx' i j T (h.trans inf_le_left) (h'.trans inf_le_left)
      rw [sub_eq_iff_eq_add] at h1
      rw [h1]
      module
  obtain ⟨b, hb⟩ := exists_res_eq M hU (V := W)
    (fun i ↦ M.res inf_le_left (x i) - χ i • σ (U i ⊓ W)) fun i j T h h' ↦ by
      rw [hsub, hsub, hσ _ _ (hW i), hσ _ _ (hW j), res_res, res_res]
      have h1 := hx' i j T (h.trans inf_le_left) (h'.trans inf_le_left)
      rw [sub_eq_iff_eq_add] at h1
      rw [h1]
      module
  refine ⟨a, b, TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ (fun i ↦ U i ⊓ (V ⊓ W))
    (V ⊓ W) (fun i ↦ homOfLE inf_le_right) (by rw [← iSup_inf_eq, hU, top_inf_eq]) _ _
      fun i ↦ ?_⟩
  show M.res inf_le_right (M.res inf_le_left a - M.res inf_le_right b) = M.res inf_le_right s
  have ha' := congrArg (M.res (inf_le_inf_left _ inf_le_left : U i ⊓ (V ⊓ W) ≤ U i ⊓ V)) (ha i)
  have hb' := congrArg (M.res (inf_le_inf_left _ inf_le_right : U i ⊓ (V ⊓ W) ≤ U i ⊓ W)) (hb i)
  rw [res_res, hsub, hσ _ _ (hV i), res_res] at ha'
  rw [res_res, hsub, hσ _ _ (hW i), res_res] at hb'
  rw [hsub, res_res, res_res, ha', hb']
  have hs : σ (U i ⊓ (V ⊓ W)) = M.res inf_le_right s := dif_pos _
  rw [← hs]
  module

end AlgebraicGeometry.Scheme.Modules

namespace StatementNotions.GromovWitten

open AlgebraicGeometry
open ClassicalLanglands (restrictFun)

/-- On the domain of a stable map of genus zero a function on the overlap of two opens that cover it
is a difference of functions on them. -/
theorem IsStableMap.exists_sub_eq {C : Scheme.{0}} {φ : C ⟶ (projectiveLine ℂ).left} {d : ℕ}
    (h : IsStableMap φ 0 d) {V W : C.Opens} (hVW : V ⊔ W = ⊤) (s : Γ(C, V ⊓ W)) :
    ∃ (a : Γ(C, V)) (b : Γ(C, W)),
      restrictFun (inf_le_left : V ⊓ W ≤ V) a - restrictFun (inf_le_right : V ⊓ W ≤ W) b = s := by
  let f := φ ≫ (projectiveLine ℂ).hom
  have := h.isProper
  let _ := HasDerivedCategory.standard C.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℂ)
  have : C.IsSeparated := Scheme.Modules.isSeparated_of_spec f
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace f
  have := Scheme.Modules.isQuasicoherent_unit C
  have := Scheme.Modules.finite_cohomology_of_coherent f
    (M := SheafOfModules.unit C.ringCatSheaf)
    ⟨inferInstance, fun V _ ↦ (inferInstance : Module.Finite Γ(C, V) Γ(C, V))⟩ 1
  have : Subsingleton (Scheme.Modules.cohomologyModule f (SheafOfModules.unit C.ringCatSheaf) 1) :=
    Module.finrank_zero_iff.1 h.genus
  exact Scheme.Modules.exists_res_sub_eq f (SheafOfModules.unit C.ringCatSheaf) hVW s

end StatementNotions.GromovWitten

end
