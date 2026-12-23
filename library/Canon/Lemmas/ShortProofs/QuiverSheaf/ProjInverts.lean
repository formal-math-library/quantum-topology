/-
The sheaf of a graded algebra is quasi-coherent.
-/
import Canon.Lemmas.ShortProofs.QuiverSheaf.BasicSections
import Canon.Lemmas.ShortProofs.QuiverSheaf.LocalInversion
import Canon.ShortProofs.AlgebraSheaf

/-!
# The sheaf of a graded algebra is quasi-coherent

Restriction from an affine open set to the basic open set of a function inverts the function and
nothing else.

## Main results

* `ShortProofs.QuiverSheaf.isCentral_gradedUnit`: the structure map is central.
* `ShortProofs.QuiverSheaf.invertsOn_gradedUnit`: quasi-coherence.
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace ShortProofs.QuiverSheaf

variable {S : Type u} {σ : Type*} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  {𝒜 : ℕ → σ} [GradedRing 𝒜] {B : Type u} [Ring B] [Algebra S B] {ℬ : ℕ → AddSubgroup B}
  (hB : IsGradedAlgebra 𝒜 ℬ)

/-- The structure map has central values. -/
theorem isCentral_gradedUnit : AlgebraSheaf.IsCentral (gradedSheaf hB) (gradedUnit hB) :=
  fun U c a => Subtype.ext (funext fun x => by
    let : Algebra (Localization (denominators x.1)) (Fibre B x.1) :=
      LocalizedModule.algebraOfIsLocalization (Localization (denominators x.1))
    exact Algebra.commutes (R := Localization (denominators x.1)) (A := Fibre B x.1) _ (a.1 x))

/-- A function `a / t ^ k` on `D(t)` is a unit exactly on `D(t a)`. -/
theorem basicOpen_awayToSection {t : S} {n : ℕ} (ht : t ∈ 𝒜 n) (k : ℕ) {a : S}
    (ha : a ∈ 𝒜 (k • n)) :
    (Proj 𝒜).basicOpen (Proj.awayToSection 𝒜 t (HomogeneousLocalization.Away.mk 𝒜 ht k a ha)) =
      Proj.basicOpen 𝒜 (t * a) := by
  refine Opens.ext (Set.ext fun x => ?_)
  simp only [SetLike.mem_coe, Proj.basicOpen_mul]
  have := x.isPrime
  constructor
  · intro hx
    have hxt := (Proj 𝒜).basicOpen_le _ hx
    refine ⟨hxt, ?_⟩
    have hu := ((Proj 𝒜).mem_basicOpen _ x hxt).1 hx
    have hv := (hu.map (Proj.stalkIso' 𝒜 x)).map (algebraMap (HomogeneousLocalization.AtPrime 𝒜
      x.asHomogeneousIdeal.toIdeal) (Localization x.asHomogeneousIdeal.toIdeal.primeCompl))
    erw [Proj.stalkIso'_germ] at hv
    change IsUnit (Localization.mk a ⟨t ^ k, _⟩) at hv
    rw [Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff _
      x.asHomogeneousIdeal.toIdeal] at hv
    exact hv
  · rintro ⟨hxt, hxa⟩
    refine ((Proj 𝒜).mem_basicOpen _ x hxt).2 ((MulEquiv.isUnit_map (Proj.stalkIso' 𝒜 x)).1 ?_)
    erw [Proj.stalkIso'_germ]
    refine (HomogeneousLocalization.isUnit_iff_isUnit_val (𝒜 := 𝒜)
      x.asHomogeneousIdeal.toIdeal _).1 ?_
    change IsUnit (Localization.mk a ⟨t ^ k, _⟩)
    rw [Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff _
      x.asHomogeneousIdeal.toIdeal]
    exact hxa

/-- The image of `a / t ^ k` is the fraction `(a • 1) / t ^ k`. -/
theorem gradedUnit_awayToSection {t : S} {n : ℕ} (ht : t ∈ 𝒜 n) (k : ℕ) {a : S}
    (ha : a ∈ 𝒜 (k • n)) (x : Proj.basicOpen 𝒜 t) :
    ((gradedUnit hB).hom.app (op (Proj.basicOpen 𝒜 t))
      (Proj.awayToSection 𝒜 t (HomogeneousLocalization.Away.mk 𝒜 ht k a ha))).1 x =
      LocalizedModule.mk (a • (1 : B)) ⟨t ^ k, (denominators x.1).pow_mem x.2 k⟩ := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact fibreUnit_mk x.1 _

/-- The restriction from `D(t)` to the basic open set of a function inverts it and nothing
else. -/
theorem inverts_basicOpen {t : S} {n : ℕ} (ht : t ∈ 𝒜 n) (hn : 0 < n)
    (g : Γ(Proj 𝒜, Proj.basicOpen 𝒜 t)) :
    Inverts (gradedSheaf hB) ((Proj 𝒜).basicOpen_le g)
      ((gradedUnit hB).hom.app (op (Proj.basicOpen 𝒜 t)) g) := by
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (Proj.basicOpenIsoAway 𝒜 t ht hn).hom).surjective g
  obtain ⟨k, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 ht z
  rw [Proj.basicOpenIsoAway_hom]
  suffices H : ∀ (W : Opens (ProjectiveSpectrum.top 𝒜)) (hW : W ≤ Proj.basicOpen 𝒜 t),
      W = Proj.basicOpen 𝒜 (t * a) → Inverts (gradedSheaf hB) hW
        ((gradedUnit hB).hom.app (op (Proj.basicOpen 𝒜 t))
          (Proj.awayToSection 𝒜 t (HomogeneousLocalization.Away.mk 𝒜 ht k a ha))) from
    H _ _ (basicOpen_awayToSection ht k ha)
  rintro W hW rfl
  set c := (gradedUnit hB).hom.app (op (Proj.basicOpen 𝒜 t))
    (Proj.awayToSection 𝒜 t (HomogeneousLocalization.Away.mk 𝒜 ht k a ha))
  have hh : t * a ∈ 𝒜 (n + k * n) := SetLike.mul_mem_graded ht ha
  have hn' : 0 < n + k * n := Nat.add_pos_left hn _
  have hpow : ∀ {s : S} {i : ℕ}, s ∈ 𝒜 i → ∀ j, s ^ j ∈ 𝒜 (i * j) := fun {s i} hs j => by
    simpa [mul_comm] using SetLike.pow_mem_graded j hs
  have hcN : ∀ (N : ℕ) (x : Proj.basicOpen 𝒜 t), (c ^ N).1 x = LocalizedModule.mk
      (a ^ N • (1 : B)) ⟨t ^ (k * N), (denominators x.1).pow_mem x.2 _⟩ := fun N x => by
    induction N with
    | zero =>
      rw [pow_zero]
      simp only [pow_zero, one_smul, mul_zero]
      exact OreLocalization.one_def
    | succ N ih =>
      rw [pow_succ]
      refine (congrArg₂ (· * ·) ih (gradedUnit_awayToSection hB ht k ha x)).trans ?_
      rw [LocalizedModule.mk_mul_mk]
      congr 1
      · rw [smul_mul_smul_comm, mul_one, pow_succ]
      · exact Subtype.ext (by simp [mul_add, pow_add, pow_mul])
  refine ⟨?_, fun y => ?_, fun a₀ ha₀ => ?_⟩
  · have hb : (t ^ k * t) • (1 : B) ∈ ℬ ((n + k * n) * 1) := by
      have := hB.smul_mem (SetLike.mul_mem_graded (hpow ht k) ht) hB.one_mem
      rwa [show n * k + n + 0 = (n + k * n) * 1 by ring] at this
    refine isUnit_iff_exists.2 ⟨fractionSection hB hh hb,
      Subtype.ext (funext fun x => ?_), Subtype.ext (funext fun x => ?_)⟩
    · refine (congrArg (· * _) (gradedUnit_awayToSection hB ht k ha ⟨x.1, hW x.2⟩)).trans ?_
      refine LocalizedModule.mk_mul_mk.trans ((LocalizedModule.mk_eq.2 ⟨1, ?_⟩).trans
        OreLocalization.one_def.symm)
      simp only [Submonoid.smul_def, smul_mul_smul_comm, mul_one, one_smul, Submonoid.coe_mul,
        pow_one]
      congr 1
      ring
    · refine (congrArg (_ * ·) (gradedUnit_awayToSection hB ht k ha ⟨x.1, hW x.2⟩)).trans ?_
      refine LocalizedModule.mk_mul_mk.trans ((LocalizedModule.mk_eq.2 ⟨1, ?_⟩).trans
        OreLocalization.one_def.symm)
      simp only [Submonoid.smul_def, smul_mul_smul_comm, mul_one, one_smul, Submonoid.coe_mul,
        pow_one]
      congr 1
      ring
  · obtain ⟨j, b, hb, rfl⟩ := exists_eq_fractionSection hB hh hn' y
    have hb' : b ∈ ℬ (n * (j + k * j)) := by
      rwa [show n * (j + k * j) = (n + k * n) * j by ring]
    refine ⟨fractionSection hB ht hb', j, Subtype.ext (funext fun x => ?_)⟩
    refine Eq.trans ?_ (congrArg (· * _) (hcN j ⟨x.1, hW x.2⟩)).symm
    refine ((LocalizedModule.mk_mul_mk).trans (LocalizedModule.mk_eq.2 ⟨1, ?_⟩)).symm
    simp only [Submonoid.smul_def, Submonoid.coe_mul, smul_mul_assoc, one_mul, smul_smul,
      one_smul]
    congr 1
    ring
  · obtain ⟨i, b, hb, rfl⟩ := exists_eq_fractionSection hB ht hn a₀
    obtain ⟨N, hN⟩ := exists_pow_smul_eq_zero hB hh hn' hb fun x hx => by
      obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.1
        ((congrFun (congrArg Subtype.val ha₀) ⟨x, hx⟩).trans (LocalizedModule.zero_mk 1).symm)
      exact ⟨u.1, u.2, by simpa [Submonoid.smul_def] using hu⟩
    refine ⟨N, Subtype.ext (funext fun x => ?_)⟩
    refine (congrArg (· * _) (hcN N x)).trans ?_
    refine LocalizedModule.mk_mul_mk.trans ((LocalizedModule.mk_eq.2
      ⟨⟨t ^ N, (denominators x.1).pow_mem x.2 N⟩, ?_⟩).trans (LocalizedModule.zero_mk 1))
    simp only [Submonoid.smul_def, one_smul, smul_zero, smul_mul_assoc,
      one_mul, smul_smul, ← mul_pow, hN]

/-- The points of an open set have basic neighbourhoods of positive degree inside it. -/
theorem exists_basicOpen_le {U : (Proj 𝒜).Opens} {x : Proj 𝒜} (hx : x ∈ U) :
    ∃ (n : ℕ) (t : S), 0 < n ∧ t ∈ 𝒜 n ∧ x ∈ Proj.basicOpen 𝒜 t ∧ Proj.basicOpen 𝒜 t ≤ U := by
  classical
  obtain ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, hxu, huU⟩ :=
    (Proj.isBasis_basicOpen 𝒜).exists_subset_of_mem_open hx U.isOpen
  rw [SetLike.mem_coe, Proj.basicOpen_eq_iSup_proj, Opens.mem_iSup] at hxu
  obtain ⟨j, hj⟩ := hxu
  obtain ⟨e, n, hen, hn, hex⟩ : ∃ e n, e ∈ 𝒜 n ∧ 0 < n ∧ e ∉ x.asHomogeneousIdeal.toIdeal := by
    by_contra h
    push Not at h
    refine x.not_irrelevant_le fun s hs => ?_
    rw [← DirectSum.sum_support_decompose 𝒜 s]
    refine Ideal.sum_mem _ fun i _ => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [← GradedRing.proj_apply, (HomogeneousIdeal.mem_irrelevant_iff 𝒜 s).1 hs]
      exact zero_mem _
    · exact h _ i (SetLike.coe_mem _) hi
  refine ⟨j + n, GradedRing.proj 𝒜 j u * e, Nat.add_pos_right _ hn,
    SetLike.mul_mem_graded (by rw [GradedRing.proj_apply]; exact SetLike.coe_mem _) hen, ?_, ?_⟩
  · exact (denominators x).mul_mem hj hex
  · refine le_trans (Proj.basicOpen_mono 𝒜 _ _ (Dvd.intro e rfl)) (le_trans ?_ huU)
    exact (le_iSup (fun j => Proj.basicOpen 𝒜 (GradedRing.proj 𝒜 j u)) j).trans
      (Proj.basicOpen_eq_iSup_proj 𝒜 u).ge

/-- A compact open set is covered by finitely many basic open sets of positive degree inside
it. -/
theorem exists_finite_cover {U : (Proj 𝒜).Opens} (hU : IsCompact (U : Set (Proj 𝒜))) :
    ∃ (κ : Type u) (_ : Finite κ) (n : κ → ℕ) (t : κ → S), (∀ i, 0 < n i ∧ t i ∈ 𝒜 (n i) ∧
      Proj.basicOpen 𝒜 (t i) ≤ U) ∧ U ≤ ⨆ i, Proj.basicOpen 𝒜 (t i) := by
  choose n t hn ht hxt htU using fun x : U => exists_basicOpen_le x.2
  obtain ⟨T, hT⟩ := hU.elim_finite_subcover (fun x : U => (Proj.basicOpen 𝒜 (t x) : Set (Proj 𝒜)))
    (fun x => (Proj.basicOpen 𝒜 (t x)).isOpen) fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxt ⟨x, hx⟩⟩
  refine ⟨T, inferInstance, fun i => n i, fun i => t i, fun i => ⟨hn _, ht _, htU _⟩,
    fun x hx => ?_⟩
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (hT hx)
  exact Opens.mem_iSup.2 ⟨⟨i, hi⟩, hxi⟩

/-- **The sheaf of a graded algebra is quasi-coherent.** -/
theorem invertsOn_gradedUnit (U : (Proj 𝒜).affineOpens) (g : Γ(Proj 𝒜, U)) :
    AlgebraSheaf.InvertsOn (gradedSheaf hB) (gradedUnit hB) U g := by
  obtain ⟨κ, _, n, t, h, hcover⟩ := exists_finite_cover U.2.isCompact
  have key : ∀ {V : (Proj 𝒜).Opens} (hV : V ≤ U.1) {s : S} {m : ℕ}, s ∈ 𝒜 m → 0 < m →
      V = Proj.basicOpen 𝒜 s → Inverts (gradedSheaf hB)
        (inf_le_left : V ⊓ (Proj 𝒜).basicOpen g ≤ V)
        (res (gradedSheaf hB) hV ((gradedUnit hB).hom.app (op U.1) g)) := by
    intro V hV s m hs hm e
    subst e
    suffices H : ∀ (W : (Proj 𝒜).Opens) (hW : W ≤ Proj.basicOpen 𝒜 s),
        (Proj 𝒜).basicOpen ((Proj 𝒜).presheaf.map (homOfLE hV).op g) = W →
        Inverts (gradedSheaf hB) hW ((gradedUnit hB).hom.app (op (Proj.basicOpen 𝒜 s))
          ((Proj 𝒜).presheaf.map (homOfLE hV).op g)) from
      H _ _ ((Proj 𝒜).basicOpen_res g (homOfLE hV).op)
    rintro W hW rfl
    exact inverts_basicOpen hB hs hm _
  exact inverts_of_cover ((Proj 𝒜).basicOpen_le g) _ (fun i => (h i).2.2) hcover
    (fun i => key _ (h i).2.1 (h i).1 rfl) fun i j a ha => (key (inf_le_left.trans (h i).2.2)
      (SetLike.mul_mem_graded (h i).2.1 (h j).2.1) (Nat.add_pos_left (h i).1 _)
      (Proj.basicOpen_mul 𝒜 _ _).symm).2.2 a ha

end ShortProofs.QuiverSheaf

end
