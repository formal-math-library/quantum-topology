import Mathlib.Topology.Spectral.Prespectral
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Model
import Canon.Lemmas.ExtendedSurface.CrossingVanishing

namespace Given_8f384dc2

namespace GivenExample

end GivenExample

noncomputable section
open scoped Classical
open Geometry Geometry.SimplicialComplex Set

namespace Cap

abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

def bv {N : ℕ} (i : Fin N) : E N := EuclideanSpace.single i (1:ℝ)

lemma bv_apply {N : ℕ} (i j : Fin N) : (bv i) j = if j = i then 1 else 0 := by
  simp [bv]

lemma bv_inj {N : ℕ} : Function.Injective (bv : Fin N → E N) := by
  intro i j h
  have := congrArg (fun x : E N => x i) h
  simp only [bv_apply] at this
  by_contra hne
  simp [hne] at this

def bvEmb {N : ℕ} : Fin N ↪ E N := ⟨bv, bv_inj⟩

lemma sum_bv {N : ℕ} (x : E N) : x = ∑ i, x i • bv i := by
  ext j
  simp [bv_apply, Finset.sum_apply]

def absFaces {N : ℕ} (L : List (Finset (Fin N))) : Set (Finset (Fin N)) :=
  {t | t.Nonempty ∧ ∃ σ ∈ L, t ⊆ σ}

/-- the explicit description of the hull of a set of basis vectors -/
def hullSet {N : ℕ} (σ : Finset (Fin N)) : Set (E N) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i, i ∉ σ → x i = 0}

lemma hullSet_convex {N : ℕ} (σ : Finset (Fin N)) : Convex ℝ (hullSet σ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
  · have h1 := hx.1 i; have h2 := hy.1 i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    positivity
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2.1, hy.2.1]
    linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi]
    ring

lemma mem_hull_iff {N : ℕ} (σ : Finset (Fin N)) (x : E N) :
    x ∈ convexHull ℝ ((σ.map bvEmb : Finset (E N)) : Set (E N)) ↔ x ∈ hullSet σ := by
  constructor
  · intro hx
    refine convexHull_min ?_ (hullSet_convex σ) hx
    intro y hy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · show 0 ≤ (bv i) j
      rw [bv_apply]; split_ifs <;> norm_num
    · show ∑ j, (bv i) j = 1
      simp [bv_apply]
    · show (bv i) j = 0
      rw [bv_apply, if_neg]; rintro rfl; exact hj hi
  · rintro ⟨h0, h1, h2⟩
    have hx : x = ∑ i ∈ σ, x i • bv i := by
      conv_lhs => rw [sum_bv x]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      rw [h2 i hi, zero_smul]
    rw [hx]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) ?_ (fun i hi => subset_convexHull ℝ _ ?_)
    · rw [← h1]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      exact h2 i hi
    · simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe]
      exact ⟨i, hi, rfl⟩

def canon {N : ℕ} (L : List (Finset (Fin N))) : SimplicialComplex ℝ (E N) :=
  SimplicialComplex.ofAffineIndependent
    { faces := {s | ∃ t ∈ absFaces L, s = t.map bvEmb}
      isRelLowerSet_faces := by
        rintro _ ⟨t, ⟨htne, σ, hσ, hts⟩, rfl⟩
        refine ⟨htne.map, fun u hu hune => ?_⟩
        refine ⟨u.preimage bv bv_inj.injOn, ⟨?_, σ, hσ, ?_⟩, ?_⟩
        · obtain ⟨y, hy⟩ := hune
          obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (hu hy)
          exact ⟨i, Finset.mem_preimage.2 hy⟩
        · intro i hi
          obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 (hu (Finset.mem_preimage.1 hi))
          rw [← bv_inj hji]; exact hts hj
        · ext y
          simp only [Finset.mem_map, Finset.mem_preimage]
          constructor
          · intro hy
            obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (hu hy)
            exact ⟨i, hy, rfl⟩
          · rintro ⟨i, hi, rfl⟩; exact hi }
    (by
      have e : (bv : Fin N → E N) = ⇑(EuclideanSpace.basisFun (Fin N) ℝ).toBasis := by
        funext i; simp [bv]
      have hli : LinearIndependent ℝ (bv : Fin N → E N) := by
        rw [e]; exact (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.linearIndependent
      refine hli.affineIndependent.range.mono fun x hx => ?_
      simp only [Set.mem_iUnion, Finset.mem_coe] at hx
      obtain ⟨_, ⟨t, _, rfl⟩, hx⟩ := hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
      exact ⟨i, rfl⟩)

lemma mem_canon_faces {N : ℕ} (L : List (Finset (Fin N))) (s : Finset (E N)) :
    s ∈ (canon L).faces ↔ ∃ t ∈ absFaces L, s = t.map bvEmb := Iff.rfl

def Sp {N : ℕ} (L : List (Finset (Fin N))) : Set (E N) := ⋃ σ ∈ L, hullSet σ

lemma canon_space {N : ℕ} (L : List (Finset (Fin N))) : (canon L).space = ⋃ σ ∈ {σ | σ ∈ L}, hullSet σ := by
  ext x
  simp only [mem_space_iff, mem_canon_faces, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨_, ⟨t, ⟨-, σ, hσ, hts⟩, rfl⟩, hx⟩
    rw [mem_hull_iff] at hx
    exact ⟨σ, hσ, hx.1, hx.2.1, fun i hi => hx.2.2 i (fun h => hi (hts h))⟩
  · rintro ⟨σ, hσ, h0, h1, h2⟩
    refine ⟨_, ⟨σ.filter (fun i => x i ≠ 0), ⟨?_, σ, hσ, Finset.filter_subset _ _⟩, rfl⟩, ?_⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : ∀ i, x i = 0 := fun i => by
        by_cases hi : i ∈ σ
        · by_contra h
          have : i ∈ σ.filter (fun i => x i ≠ 0) := Finset.mem_filter.2 ⟨hi, h⟩
          rw [hne] at this; exact absurd this (Finset.notMem_empty _)
        · exact h2 i hi
      simp [this] at h1
    · rw [mem_hull_iff]
      refine ⟨h0, h1, fun i hi => ?_⟩
      by_cases hiσ : i ∈ σ
      · by_contra h; exact hi (Finset.mem_filter.2 ⟨hiσ, h⟩)
      · exact h2 i hiσ

lemma mem_canon_space {N : ℕ} (L : List (Finset (Fin N))) (x : E N) :
    x ∈ (canon L).space ↔ ∃ σ ∈ L, x ∈ hullSet σ := by
  rw [canon_space]; simp

lemma canon_faces_finite {N : ℕ} (L : List (Finset (Fin N))) : (canon L).faces.Finite := by
  have : (canon L).faces ⊆ (fun t : Finset (Fin N) => t.map bvEmb) '' Set.univ := by
    rintro _ ⟨t, -, rfl⟩; exact ⟨t, trivial, rfl⟩
  exact (Set.finite_univ.image _).subset this

end Cap

end

noncomputable section
open scoped Classical
open Geometry Geometry.SimplicialComplex Set

namespace Cap

def fs {n : ℕ} (i : Fin n) : Fin n →₀ ℝ := Finsupp.single i (1:ℝ)

def hullF {n : ℕ} (σ : Finset (Fin n)) : Set (Fin n →₀ ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∀ i, i ∉ σ → y i = 0}

lemma hullF_convex {n : ℕ} (σ : Finset (Fin n)) : Convex ℝ (hullF σ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
  · have h1 := hx.1 i; have h2 := hy.1 i
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.1, hy.2.1]
    linarith
  · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hx.2.2 i hi, hy.2.2 i hi]
    ring

lemma sum_fs {n : ℕ} (x : Fin n →₀ ℝ) : x = ∑ i, x i • fs i := by
  ext j
  simp [fs]

lemma mem_hullF_iff {n : ℕ} (σ : Finset (Fin n)) (x : Fin n →₀ ℝ) :
    x ∈ convexHull ℝ ((σ.image fs : Finset (Fin n →₀ ℝ)) : Set (Fin n →₀ ℝ)) ↔ x ∈ hullF σ := by
  constructor
  · intro hx
    refine convexHull_min ?_ (hullF_convex σ) hx
    intro y hy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · simp only [fs, Finsupp.single_apply]; split_ifs <;> norm_num
    · simp [fs, Finsupp.single_apply]
    · simp only [fs, Finsupp.single_apply]; rw [if_neg]; rintro rfl; exact hj hi
  · rintro ⟨h0, h1, h2⟩
    have hx : x = ∑ i ∈ σ, x i • fs i := by
      conv_lhs => rw [sum_fs x]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      rw [h2 i hi, zero_smul]
    rw [hx]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) ?_ (fun i hi => subset_convexHull ℝ _ ?_)
    · rw [← h1]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      exact h2 i hi
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨i, hi, rfl⟩

lemma mem_stdSimplex1 (y : Fin 2 →₀ ℝ) :
    y ∈ (SimplicialComplex.stdSimplex 1).space ↔ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 := by
  rw [mem_space_iff]
  constructor
  · rintro ⟨_, ⟨t, -, rfl⟩, hy⟩
    have := (mem_hullF_iff t y).1 hy
    exact ⟨this.1, this.2.1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨_, ⟨Finset.univ, ?_, rfl⟩, (mem_hullF_iff _ y).2 ⟨h0, h1, fun i hi => absurd (Finset.mem_univ i) hi⟩⟩
    exact Finset.univ_nonempty

lemma mem_stdBoundary2 (y : Fin 3 →₀ ℝ) :
    y ∈ (SimplicialComplex.stdSimplexBoundary 2).space ↔
      (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∃ i, y i = 0 := by
  rw [mem_space_iff]
  constructor
  · rintro ⟨_, ⟨t, ⟨-, htu⟩, rfl⟩, hy⟩
    have := (mem_hullF_iff t y).1 hy
    refine ⟨this.1, this.2.1, ?_⟩
    by_contra hne
    apply htu
    ext i
    simp only [Finset.mem_univ, iff_true]
    by_contra hi
    exact hne ⟨i, this.2.2 i hi⟩
  · rintro ⟨h0, h1, i, hi⟩
    refine ⟨_, ⟨Finset.univ.erase i, ⟨?_, ?_⟩, rfl⟩, (mem_hullF_iff _ y).2 ⟨h0, h1, fun j hj => ?_⟩⟩
    · exact ⟨i + 1, Finset.mem_erase.2 ⟨by fin_cases i <;> decide, Finset.mem_univ _⟩⟩
    · intro h
      have := Finset.mem_univ i
      rw [← h] at this
      exact absurd this (Finset.notMem_erase _ _)
    · by_cases hji : j = i
      · rw [hji]; exact hi
      · exact absurd (Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩) hj

lemma std_faces_finite (K : PreAbstractSimplicialComplex (Fin 2)) :
    (SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces.Finite :=
  (Set.finite_univ.image (fun s : Finset (Fin 2) => Finset.image (fun i => Finsupp.single i (1:ℝ)) s)).subset
    (by rintro _ ⟨t, -, rfl⟩; exact ⟨t, trivial, rfl⟩)

lemma std_faces_finite3 (K : PreAbstractSimplicialComplex (Fin 3)) :
    (SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces.Finite :=
  (Set.finite_univ.image (fun s : Finset (Fin 3) => Finset.image (fun i => Finsupp.single i (1:ℝ)) s)).subset
    (by rintro _ ⟨t, -, rfl⟩; exact ⟨t, trivial, rfl⟩)

end Cap

end

noncomputable section
open scoped Classical
open Geometry Geometry.SimplicialComplex Set

namespace Cap

theorem plEquiv_of_affine {N n : ℕ} (K : SimplicialComplex ℝ (E N))
    (K' : SimplicialComplex ℝ (Fin n →₀ ℝ))
    (hK : K.faces.Finite) (hK' : K'.faces.Finite) (hcard : ∀ s ∈ K.faces, s.card ≤ 2)
    (g : E N →ᵃ[ℝ] (Fin n →₀ ℝ)) (e : K.space ≃ K'.space)
    (hg : ∀ x : K.space, (e x : Fin n →₀ ℝ) = g x) :
    Nonempty (PLEquiv K K') := by
  have ginj : ∀ x ∈ K.space, ∀ y ∈ K.space, g x = g y → x = y := by
    intro x hx y hy hxy
    have : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Subtype.ext (by rw [hg, hg]; exact hxy)
    exact congrArg Subtype.val (e.injective this)
  have himg : ∀ s : Finset (E N), convexHull ℝ ((s.image g : Finset _) : Set (Fin n →₀ ℝ)) =
      g '' convexHull ℝ (s : Set (E N)) := by
    intro s; rw [Finset.coe_image, AffineMap.image_convexHull]
  let T : SimplicialComplex ℝ (Fin n →₀ ℝ) :=
    { faces := {u | ∃ s ∈ K.faces, u = s.image g}
      isRelLowerSet_faces := by
        rintro _ ⟨s, hs, rfl⟩
        refine ⟨(K.nonempty_of_mem_faces hs).image _, fun v hv hvne => ?_⟩
        refine ⟨s.filter (fun a => g a ∈ v), K.down_closed hs (Finset.filter_subset _ _) ?_, ?_⟩
        · obtain ⟨y, hy⟩ := hvne
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hv hy)
          exact ⟨a, Finset.mem_filter.2 ⟨ha, hy⟩⟩
        · ext y
          simp only [Finset.mem_image, Finset.mem_filter]
          constructor
          · intro hy
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hv hy)
            exact ⟨a, ⟨ha, hy⟩, rfl⟩
          · rintro ⟨a, ⟨-, ha⟩, rfl⟩; exact ha
      indep := by
        rintro _ ⟨s, hs, rfl⟩
        have h2 := hcard s hs
        have h1 : 0 < s.card := Finset.card_pos.2 (K.nonempty_of_mem_faces hs)
        have hcases : s.card = 1 ∨ s.card = 2 := by omega
        rcases hcases with h | h
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
          rw [Finset.image_singleton]
          have : Subsingleton {x // x ∈ ({g a} : Finset (Fin n →₀ ℝ))} :=
            ⟨fun x y => Subtype.ext (by
              rw [Finset.mem_singleton.1 x.2, Finset.mem_singleton.1 y.2])⟩
          exact affineIndependent_of_subsingleton ℝ _
        · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
          have hne : g a ≠ g b := fun h' => hab (ginj a (K.subset_space hs (by simp)) b
            (K.subset_space hs (by simp)) h')
          have := (affineIndependent_of_ne ℝ hne).range
          refine this.mono (s := ((Finset.image g {a, b} : Finset _) : Set (Fin n →₀ ℝ))) ?_
          intro y hy
          simp only [Finset.coe_image, Finset.coe_insert, Finset.coe_singleton, Set.mem_image,
            Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          obtain ⟨x, hx | hx, rfl⟩ := hy
          · exact ⟨0, by simp [hx]⟩
          · exact ⟨1, by simp [hx]⟩
      inter_subset_convexHull := by
        rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
        rw [himg, himg]
        rintro _ ⟨⟨a, ha, rfl⟩, b, hb, hba⟩
        have hab : b = a := ginj b (K.convexHull_subset_space ht hb) a
          (K.convexHull_subset_space hs ha) hba
        subst hab
        have hmem := K.inter_subset_convexHull hs ht ⟨ha, hb⟩
        have : g '' convexHull ℝ ((s : Set (E N)) ∩ t) ⊆
            convexHull ℝ (((s.image g : Finset _) : Set (Fin n →₀ ℝ)) ∩ (t.image g : Finset _)) := by
          rw [AffineMap.image_convexHull]
          apply convexHull_mono
          rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
          exact ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz'⟩
        exact this ⟨b, hmem, rfl⟩ }
  have hTfin : T.faces.Finite := (hK.image fun s => s.image g).subset
    (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩)
  have hTspace : T.space = K'.space := by
    ext y
    rw [mem_space_iff]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, hy⟩
      rw [himg] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have := (e ⟨x, K.convexHull_subset_space hs hx⟩).2
      rwa [hg] at this
    · intro hy
      obtain ⟨s, hs, hx⟩ := mem_space_iff.1 (e.symm ⟨y, hy⟩).2
      refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
      rw [himg]
      refine ⟨_, hx, ?_⟩
      rw [← hg, Equiv.apply_symm_apply]
  refine ⟨⟨e, ⟨hK, K, hK, rfl, fun s _ => ⟨g, fun x _ => hg x⟩⟩, ⟨hK', T, hTfin, hTspace, ?_⟩⟩⟩
  rintro _ ⟨s, hs, rfl⟩
  have h2 := hcard s hs
  have h1 : 0 < s.card := Finset.card_pos.2 (K.nonempty_of_mem_faces hs)
  have hcases : s.card = 1 ∨ s.card = 2 := by omega
  have key : ∀ (h : (Fin n →₀ ℝ) →ᵃ[ℝ] E N), (∀ a ∈ convexHull ℝ (s : Set (E N)), h (g a) = a) →
      ∀ y : K'.space, (y : Fin n →₀ ℝ) ∈ convexHull ℝ ((s.image g : Finset _) : Set (Fin n →₀ ℝ)) →
        ((e.symm y : K.space) : E N) = h y := by
    intro h hh y hy
    rw [himg] at hy
    obtain ⟨a, ha, hay⟩ := hy
    have : e.symm y = ⟨a, K.convexHull_subset_space hs ha⟩ := by
      rw [Equiv.symm_apply_eq]; exact Subtype.ext (by rw [hg, hay])
    rw [this, ← hay, hh a ha]
  rcases hcases with h | h
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
    refine ⟨AffineMap.const ℝ _ a, key _ ?_⟩
    intro b hb
    simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hb
    simp [hb]
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
    have hne : g b - g a ≠ 0 := fun h' => hab (ginj a (K.subset_space hs (by simp)) b
      (K.subset_space hs (by simp)) (sub_eq_zero.1 h').symm)
    obtain ⟨i, hi⟩ : ∃ i, (g b - g a) i ≠ 0 := by
      by_contra hcon
      apply hne
      ext i
      by_contra h'
      exact hcon ⟨i, h'⟩
    let φ : (Fin n →₀ ℝ) →ₗ[ℝ] ℝ := ((g b - g a) i)⁻¹ • Finsupp.lapply i
    have hφ : φ (g b - g a) = 1 := by
      simp only [φ, LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul]
      exact inv_mul_cancel₀ hi
    let h : (Fin n →₀ ℝ) →ᵃ[ℝ] E N :=
      (φ.smulRight (b - a)).toAffineMap.comp (AffineMap.id ℝ _ - AffineMap.const ℝ _ (g a)) +
        AffineMap.const ℝ _ a
    refine ⟨h, key h ?_⟩
    intro c hc
    rw [Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap] at hc
    obtain ⟨t, -, rfl⟩ := hc
    have : g (AffineMap.lineMap a b t) - g a = t • (g b - g a) := by
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply]
      simp [sub_eq_add_neg]
    simp only [h, AffineMap.coe_add, AffineMap.coe_comp, LinearMap.coe_toAffineMap, Pi.add_apply,
      Function.comp_apply, AffineMap.coe_sub, AffineMap.coe_id, AffineMap.coe_const,
      Pi.sub_apply, id_eq, Function.const_apply, LinearMap.smulRight_apply, this, map_smul, hφ]
    rw [AffineMap.lineMap_apply]
    simp [add_comm]

end Cap

end

noncomputable section
open scoped Classical
open Geometry Geometry.SimplicialComplex Set

namespace Cap

def coordL {N : ℕ} (i : Fin N) : E N →ₗ[ℝ] ℝ :=
  { toFun := fun x => x i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

@[simp] lemma coordL_apply {N : ℕ} (i : Fin N) (x : E N) : coordL i x = x i := rfl

lemma hullSet_pair {N : ℕ} {p q : Fin N} (hpq : p ≠ q) (x : E N) :
    x ∈ hullSet {p, q} ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = (1 - s) • bv p + s • bv q := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    have hsum : x p + x q = 1 := by
      rw [← h1]
      rw [← Finset.sum_subset (Finset.subset_univ ({p, q} : Finset (Fin N)))
        (fun i _ hi => h2 i hi), Finset.sum_pair hpq]
    refine ⟨x q, h0 q, by linarith [h0 p], ?_⟩
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, bv_apply, smul_eq_mul]
    by_cases hip : i = p
    · subst hip; simp [hpq]; linarith
    · by_cases hiq : i = q
      · subst hiq; simp [hip]
      · simp [hip, hiq]; exact h2 i (by simp [hip, hiq])
  · rintro ⟨s, hs0, hs1, rfl⟩
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, bv_apply, smul_eq_mul]
      have : 0 ≤ 1 - s := by linarith
      split_ifs <;> positivity
    · simp only [PiLp.add_apply, PiLp.smul_apply, bv_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      simp
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [bv_apply, hi.1, hi.2]

def pathL {N : ℕ} (u : ℕ → Fin N) (k : ℕ) : List (Finset (Fin N)) :=
  (List.range k).map (fun j => {u j, u (j+1)})

lemma mem_pathL {N : ℕ} (u : ℕ → Fin N) (k : ℕ) (σ : Finset (Fin N)) :
    σ ∈ pathL u k ↔ ∃ j < k, σ = {u j, u (j+1)} := by
  simp [pathL, eq_comm]

def posL {N : ℕ} (u : ℕ → Fin N) (k : ℕ) : E N →ₗ[ℝ] ℝ :=
  ∑ m ∈ Finset.range (k+1), ((m:ℝ)/k) • coordL (u m)

lemma posL_bv {N : ℕ} (u : ℕ → Fin N) (k : ℕ) (hu : Set.InjOn u (Set.Iic k)) (j : ℕ) (hj : j ≤ k) :
    posL u k (bv (u j)) = j / k := by
  simp only [posL, LinearMap.sum_apply, LinearMap.smul_apply, coordL_apply, bv_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro m hm hmj
    rw [if_neg, mul_zero]
    intro h
    exact hmj (hu (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) hj h)
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) h

lemma posL_edge {N : ℕ} (u : ℕ → Fin N) (k : ℕ) (hu : Set.InjOn u (Set.Iic k)) (j : ℕ) (hj : j < k)
    (s : ℝ) : posL u k ((1 - s) • bv (u j) + s • bv (u (j+1))) = (j + s) / k := by
  rw [map_add, map_smul, map_smul, posL_bv u k hu j hj.le, posL_bv u k hu (j+1) hj]
  simp only [smul_eq_mul]; push_cast; ring

lemma path_mem {N : ℕ} (u : ℕ → Fin N) (k : ℕ) (hu : Set.InjOn u (Set.Iic k)) (x : E N) :
    x ∈ (canon (pathL u k)).space ↔
      ∃ j < k, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = (1 - s) • bv (u j) + s • bv (u (j+1)) := by
  rw [mem_canon_space]
  constructor
  · rintro ⟨σ, hσ, hx⟩
    obtain ⟨j, hj, rfl⟩ := (mem_pathL u k σ).1 hσ
    have hne : u j ≠ u (j+1) := fun h => by
      have := hu (show j ∈ Set.Iic k from hj.le) (show j+1 ∈ Set.Iic k from hj) h
      omega
    exact ⟨j, hj, (hullSet_pair hne x).1 hx⟩
  · rintro ⟨j, hj, hs⟩
    have hne : u j ≠ u (j+1) := fun h => by
      have := hu (show j ∈ Set.Iic k from hj.le) (show j+1 ∈ Set.Iic k from hj) h
      omega
    exact ⟨_, (mem_pathL u k _).2 ⟨j, hj, rfl⟩, (hullSet_pair hne x).2 hs⟩

lemma path_pos_inj {N : ℕ} (u : ℕ → Fin N) (k : ℕ) (hk : 0 < k) (hu : Set.InjOn u (Set.Iic k))
    (x y : E N) (hx : x ∈ (canon (pathL u k)).space) (hy : y ∈ (canon (pathL u k)).space)
    (h : posL u k x = posL u k y) : x = y := by
  obtain ⟨j, hj, s, hs0, hs1, rfl⟩ := (path_mem u k hu x).1 hx
  obtain ⟨j', hj', s', hs0', hs1', rfl⟩ := (path_mem u k hu y).1 hy
  rw [posL_edge u k hu j hj, posL_edge u k hu j' hj'] at h
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h' : (j:ℝ) + s = j' + s' := by
    field_simp at h; linarith
  rcases Nat.lt_trichotomy j j' with hlt | heq | hgt
  · have : (j:ℝ) + 1 ≤ j' := by exact_mod_cast hlt
    have hs : s = 1 := by linarith
    have hs' : s' = 0 := by linarith
    have hjj : j' = j + 1 := by
      have : (j':ℝ) = j + 1 := by linarith
      exact_mod_cast this
    subst hs hs' hjj
    simp
  · subst heq
    have : s = s' := by linarith
    rw [this]
  · have : (j':ℝ) + 1 ≤ j := by exact_mod_cast hgt
    have hs : s' = 1 := by linarith
    have hs' : s = 0 := by linarith
    have hjj : j = j' + 1 := by
      have : (j:ℝ) = j' + 1 := by linarith
      exact_mod_cast this
    subst hs hs' hjj
    simp

lemma path_pos_surj {N : ℕ} (u : ℕ → Fin N) (k : ℕ) (hk : 0 < k) (hu : Set.InjOn u (Set.Iic k))
    (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ∃ x ∈ (canon (pathL u k)).space, posL u k x = τ := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  by_cases hτ : τ = 1
  · refine ⟨(1 - (1:ℝ)) • bv (u (k-1)) + (1:ℝ) • bv (u (k-1+1)),
      (path_mem u k hu _).2 ⟨k-1, by omega, 1, by norm_num, le_refl _, rfl⟩, ?_⟩
    rw [posL_edge u k hu (k-1) (by omega), hτ]
    have : ((k-1 : ℕ) : ℝ) = k - 1 := by
      rw [Nat.cast_sub hk]; simp
    rw [this]; field_simp; ring
  · have hlt : τ < 1 := lt_of_le_of_ne h1 hτ
    have hkτ : 0 ≤ k * τ := by positivity
    set j := ⌊k * τ⌋₊ with hjdef
    have hj1 : (j:ℝ) ≤ k * τ := Nat.floor_le hkτ
    have hj2 : k * τ < j + 1 := Nat.lt_floor_add_one _
    have hjk : j < k := by
      have : (j:ℝ) < k := by nlinarith
      exact_mod_cast this
    refine ⟨(1 - (k * τ - j)) • bv (u j) + (k * τ - j) • bv (u (j+1)),
      (path_mem u k hu _).2 ⟨j, hjk, k * τ - j, by linarith, by linarith, rfl⟩, ?_⟩
    rw [posL_edge u k hu j hjk]
    field_simp; ring

lemma path_pos_range {N : ℕ} (u : ℕ → Fin N) (k : ℕ) (hk : 0 < k) (hu : Set.InjOn u (Set.Iic k))
    (x : E N) (hx : x ∈ (canon (pathL u k)).space) : 0 ≤ posL u k x ∧ posL u k x ≤ 1 := by
  obtain ⟨j, hj, s, hs0, hs1, rfl⟩ := (path_mem u k hu x).1 hx
  rw [posL_edge u k hu j hj]
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have : (j:ℝ) + 1 ≤ k := by exact_mod_cast hj
  constructor
  · positivity
  · rw [div_le_one hk']; linarith

lemma canon_card_le {N : ℕ} (L : List (Finset (Fin N))) (h : ∀ σ ∈ L, σ.card ≤ 2) :
    ∀ s ∈ (canon L).faces, s.card ≤ 2 := by
  rintro _ ⟨t, ⟨-, σ, hσ, hts⟩, rfl⟩
  rw [Finset.card_map]
  exact (Finset.card_le_card hts).trans (h σ hσ)

lemma pathL_card {N : ℕ} (u : ℕ → Fin N) (k : ℕ) : ∀ σ ∈ pathL u k, σ.card ≤ 2 := by
  intro σ hσ
  obtain ⟨j, -, rfl⟩ := (mem_pathL u k σ).1 hσ
  exact Finset.card_le_two

theorem path_isBall {N : ℕ} (u : ℕ → Fin N) (k : ℕ) (hk : 0 < k) (hu : Set.InjOn u (Set.Iic k)) :
    (canon (pathL u k)).IsCombinatorialBall 1 := by
  let g : E N →ᵃ[ℝ] (Fin 2 →₀ ℝ) :=
    ((posL u k).smulRight (fs 1 - fs 0 : Fin 2 →₀ ℝ)).toAffineMap + AffineMap.const ℝ _ (fs 0)
  have hgx : ∀ x, g x = (1 - posL u k x) • fs 0 + posL u k x • fs 1 := by
    intro x
    simp only [g, AffineMap.coe_add, LinearMap.coe_toAffineMap, Pi.add_apply,
      LinearMap.smulRight_apply, AffineMap.coe_const, Function.const_apply]
    module
  have hmem : ∀ x ∈ (canon (pathL u k)).space, g x ∈ (SimplicialComplex.stdSimplex 1).space := by
    intro x hx
    obtain ⟨h0, h1⟩ := path_pos_range u k hk hu x hx
    rw [mem_stdSimplex1, hgx]
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [fs] <;> linarith
    · simp [fs, Fin.sum_univ_two]
  let f : (canon (pathL u k)).space → (SimplicialComplex.stdSimplex 1).space :=
    fun x => ⟨g x, hmem x x.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h := congrArg (fun z : (SimplicialComplex.stdSimplex 1).space => (z : Fin 2 →₀ ℝ) 1) hxy
      simp only [f, hgx] at h
      simp [fs] at h
      exact Subtype.ext (path_pos_inj u k hk hu x y x.2 y.2 h)
    · intro y
      obtain ⟨h0, h1⟩ := (mem_stdSimplex1 y).1 y.2
      rw [Fin.sum_univ_two] at h1
      obtain ⟨x, hx, hpos⟩ := path_pos_surj u k hk hu ((y : Fin 2 →₀ ℝ) 1) (h0 1)
        (by linarith [h0 0])
      refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
      simp only [f, hgx, hpos]
      ext i
      fin_cases i
      · simp [fs]; linarith
      · simp [fs]
  exact plEquiv_of_affine _ _ (canon_faces_finite _) (std_faces_finite _)
    (canon_card_le _ (pathL_card u k)) g (Equiv.ofBijective f hf) (fun x => rfl)

end Cap

end

noncomputable section
open scoped Classical
open Geometry Geometry.SimplicialComplex Set

namespace Cap

def cycL {N : ℕ} (c : ℕ → Fin N) (k : ℕ) : List (Finset (Fin N)) :=
  {c (k+1), c 0} :: {c 0, c 1} :: pathL (fun j => c (j+1)) k

def sumL {N : ℕ} (u : ℕ → Fin N) (k : ℕ) : E N →ₗ[ℝ] ℝ :=
  ∑ m ∈ Finset.range (k+1), coordL (u m)

lemma sumL_bv {N : ℕ} (u : ℕ → Fin N) (k : ℕ) (hu : Set.InjOn u (Set.Iic k)) (j : ℕ) (hj : j ≤ k) :
    sumL u k (bv (u j)) = 1 := by
  simp only [sumL, LinearMap.sum_apply, coordL_apply, bv_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro m hm hmj
    rw [if_neg]
    intro h
    exact hmj (hu (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) hj h)
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) h

lemma sumL_bv0 {N : ℕ} (u : ℕ → Fin N) (k : ℕ) (i : Fin N) (hi : ∀ m ≤ k, u m ≠ i) :
    sumL u k (bv i) = 0 := by
  simp only [sumL, LinearMap.sum_apply, coordL_apply, bv_apply]
  apply Finset.sum_eq_zero
  intro m hm
  rw [if_neg (hi m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)))]

lemma posL_bv0 {N : ℕ} (u : ℕ → Fin N) (k : ℕ) (i : Fin N) (hi : ∀ m ≤ k, u m ≠ i) :
    posL u k (bv i) = 0 := by
  simp only [posL, LinearMap.sum_apply, LinearMap.smul_apply, coordL_apply, bv_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro m hm
  rw [if_neg (hi m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))), mul_zero]

theorem cycle_isSphere {N : ℕ} (c : ℕ → Fin N) (k : ℕ) (hk : 0 < k)
    (hc : Set.InjOn c (Set.Iic (k+1))) : (canon (cycL c k)).IsCombinatorialSphere 1 := by
  set u : ℕ → Fin N := fun j => c (j+1) with hudef
  have hu : Set.InjOn u (Set.Iic k) := by
    intro a ha b hb hab
    have := hc (show a+1 ∈ Set.Iic (k+1) from Nat.succ_le_succ ha)
      (show b+1 ∈ Set.Iic (k+1) from Nat.succ_le_succ hb) hab
    omega
  have hc0 : ∀ m ≤ k, u m ≠ c 0 := by
    intro m hm h
    have := hc (show m+1 ∈ Set.Iic (k+1) from Nat.succ_le_succ hm)
      (show 0 ∈ Set.Iic (k+1) from Nat.zero_le _) h
    omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkk : ((k:ℕ):ℝ) / k = 1 := div_self hk'.ne'
  have G0u : ∀ j ≤ k, (bv (u j) : E N) (c 0) = 0 := fun j hj => by
    rw [bv_apply, if_neg (hc0 j hj).symm]
  have G0c : (bv (c 0) : E N) (c 0) = 1 := by rw [bv_apply, if_pos rfl]
  let g : E N →ᵃ[ℝ] (Fin 3 →₀ ℝ) :=
    ((coordL (c 0)).smulRight (fs 0 : Fin 3 →₀ ℝ) + (sumL u k - posL u k).smulRight (fs 1)
      + (posL u k).smulRight (fs 2)).toAffineMap
  have hgx : ∀ x, g x = x (c 0) • fs 0 + (sumL u k x - posL u k x) • fs 1 + posL u k x • fs 2 := by
    intro x; rfl
  have hmemc : ∀ x : E N, x ∈ (canon (cycL c k)).space ↔
      x ∈ (canon (pathL u k)).space ∨
      (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = (1 - s) • bv (c 0) + s • bv (u 0)) ∨
      (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = (1 - s) • bv (u k) + s • bv (c 0)) := by
    intro x
    rw [mem_canon_space, mem_canon_space]
    simp only [cycL, List.mem_cons, exists_eq_or_imp]
    rw [hullSet_pair (hc0 k le_rfl), hullSet_pair (hc0 0 (Nat.zero_le _)).symm]
    constructor
    · rintro (h | h | h)
      exacts [Or.inr (Or.inr h), Or.inr (Or.inl h), Or.inl h]
    · rintro (h | h | h)
      exacts [Or.inr (Or.inr h), Or.inr (Or.inl h), Or.inl h]
  have gI : ∀ x ∈ (canon (pathL u k)).space,
      g x = (1 - posL u k x) • fs 1 + posL u k x • fs 2 := by
    intro x hx
    obtain ⟨j, hj, s, -, -, rfl⟩ := (path_mem u k hu x).1 hx
    rw [hgx]
    have h0 : ((1 - s) • bv (u j) + s • bv (u (j+1)) : E N) (c 0) = 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, G0u j hj.le, G0u (j+1) hj, smul_eq_mul]; ring
    have h1 : sumL u k ((1 - s) • bv (u j) + s • bv (u (j+1))) = 1 := by
      rw [map_add, map_smul, map_smul, sumL_bv u k hu j hj.le, sumL_bv u k hu (j+1) hj]
      simp
    rw [h0, h1, zero_smul, zero_add]
  have gII : ∀ s : ℝ, g ((1 - s) • bv (c 0) + s • bv (u 0)) = (1 - s) • fs 0 + s • fs 1 := by
    intro s
    rw [hgx]
    have h0 : ((1 - s) • bv (c 0) + s • bv (u 0) : E N) (c 0) = 1 - s := by
      simp only [PiLp.add_apply, PiLp.smul_apply, G0u 0 (Nat.zero_le _), G0c, smul_eq_mul]; ring
    have h1 : sumL u k ((1 - s) • bv (c 0) + s • bv (u 0)) = s := by
      rw [map_add, map_smul, map_smul, sumL_bv u k hu 0 (Nat.zero_le _), sumL_bv0 u k _ hc0]
      simp
    have h2 : posL u k ((1 - s) • bv (c 0) + s • bv (u 0)) = 0 := by
      rw [map_add, map_smul, map_smul, posL_bv u k hu 0 (Nat.zero_le _), posL_bv0 u k _ hc0]
      simp
    rw [h0, h1, h2, sub_zero, zero_smul, add_zero]
  have gIII : ∀ s : ℝ, g ((1 - s) • bv (u k) + s • bv (c 0)) = (1 - s) • fs 2 + s • fs 0 := by
    intro s
    rw [hgx]
    have h0 : ((1 - s) • bv (u k) + s • bv (c 0) : E N) (c 0) = s := by
      simp only [PiLp.add_apply, PiLp.smul_apply, G0u k le_rfl, G0c, smul_eq_mul]; ring
    have h1 : sumL u k ((1 - s) • bv (u k) + s • bv (c 0)) = 1 - s := by
      rw [map_add, map_smul, map_smul, sumL_bv u k hu k le_rfl, sumL_bv0 u k _ hc0]
      simp
    have h2 : posL u k ((1 - s) • bv (u k) + s • bv (c 0)) = 1 - s := by
      rw [map_add, map_smul, map_smul, posL_bv u k hu k le_rfl, posL_bv0 u k _ hc0, hkk]
      simp
    rw [h0, h1, h2, sub_self, zero_smul, add_zero, add_comm]
  have hmem : ∀ x ∈ (canon (cycL c k)).space, g x ∈ (SimplicialComplex.stdSimplexBoundary 2).space := by
    intro x hx
    rw [mem_stdBoundary2]
    rcases (hmemc x).1 hx with h | ⟨s, hs0, hs1, rfl⟩ | ⟨s, hs0, hs1, rfl⟩
    · obtain ⟨h0, h1⟩ := path_pos_range u k hk hu x h
      rw [gI x h]
      refine ⟨fun i => ?_, ?_, 0, ?_⟩
      · fin_cases i <;> simp [fs] <;> linarith
      · simp [fs, Fin.sum_univ_three]
      · simp [fs]
    · rw [gII]
      refine ⟨fun i => ?_, ?_, 2, ?_⟩
      · fin_cases i <;> simp [fs] <;> linarith
      · simp [fs, Fin.sum_univ_three]
      · simp [fs]
    · rw [gIII]
      refine ⟨fun i => ?_, ?_, 1, ?_⟩
      · fin_cases i <;> simp [fs] <;> linarith
      · simp [fs, Fin.sum_univ_three]
      · simp [fs]
  let f : (canon (cycL c k)).space → (SimplicialComplex.stdSimplexBoundary 2).space :=
    fun x => ⟨g x, hmem x x.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have h : g x = g y := congrArg Subtype.val hxy
      apply Subtype.ext
      show x = y
      have e0 := congrArg (fun z : Fin 3 →₀ ℝ => z 0) h
      have e1 := congrArg (fun z : Fin 3 →₀ ℝ => z 1) h
      have e2 := congrArg (fun z : Fin 3 →₀ ℝ => z 2) h
      rcases (hmemc x).1 hx with hx' | ⟨s, hs0, hs1, rfl⟩ | ⟨s, hs0, hs1, rfl⟩ <;>
      rcases (hmemc y).1 hy with hy' | ⟨t, ht0, ht1, rfl⟩ | ⟨t, ht0, ht1, rfl⟩
      · rw [gI x hx', gI y hy'] at e2
        simp [fs] at e2
        exact path_pos_inj u k hk hu x y hx' hy' e2
      · rw [gI x hx', gII] at e0 e2
        simp [fs] at e0 e2
        have ht : t = 1 := by linarith
        subst ht
        refine path_pos_inj u k hk hu x _ hx' ?_ ?_
        · exact (path_mem u k hu _).2 ⟨0, hk, 0, le_rfl, zero_le_one, by simp⟩
        · rw [e2, map_add, map_smul, map_smul, posL_bv u k hu 0 (Nat.zero_le _)]; simp
      · rw [gI x hx', gIII] at e0 e2
        simp [fs] at e0 e2
        have ht : t = 0 := by linarith
        subst ht
        refine path_pos_inj u k hk hu x _ hx' ?_ ?_
        · exact (path_mem u k hu _).2 ⟨k-1, by omega, 1, zero_le_one, le_rfl, by
            have : k - 1 + 1 = k := by omega
            simp [this]⟩
        · rw [e2, map_add, map_smul, map_smul, posL_bv u k hu k le_rfl, hkk]; simp
      · rw [gII, gI y hy'] at e0 e2
        simp [fs] at e0 e2
        have hs : s = 1 := by linarith
        subst hs
        refine path_pos_inj u k hk hu _ y ?_ hy' ?_
        · exact (path_mem u k hu _).2 ⟨0, hk, 0, le_rfl, zero_le_one, by simp⟩
        · rw [← e2, map_add, map_smul, map_smul, posL_bv u k hu 0 (Nat.zero_le _)]; simp
      · rw [gII, gII] at e1
        simp [fs] at e1
        rw [e1]
      · rw [gII, gIII] at e1 e2
        simp [fs] at e1 e2
        have hs : s = 0 := by linarith
        have ht : t = 1 := by linarith
        subst hs ht
        simp
      · rw [gIII, gI y hy'] at e0 e2
        simp [fs] at e0 e2
        have hs : s = 0 := by linarith
        subst hs
        refine path_pos_inj u k hk hu _ y ?_ hy' ?_
        · exact (path_mem u k hu _).2 ⟨k-1, by omega, 1, zero_le_one, le_rfl, by
            have : k - 1 + 1 = k := by omega
            simp [this]⟩
        · rw [← e2, map_add, map_smul, map_smul, posL_bv u k hu k le_rfl, hkk]; simp
      · rw [gIII, gII] at e1 e2
        simp [fs] at e1 e2
        have hs : s = 1 := by linarith
        have ht : t = 0 := by linarith
        subst hs ht
        simp
      · rw [gIII, gIII] at e0
        simp [fs] at e0
        rw [e0]
    · rintro ⟨y, hy⟩
      obtain ⟨h0, h1, i, hi⟩ := (mem_stdBoundary2 y).1 hy
      rw [Fin.sum_univ_three] at h1
      have y0 := h0 0; have y1 := h0 1; have y2 := h0 2
      fin_cases i
      · obtain ⟨x, hx, hpos⟩ := path_pos_surj u k hk hu (y 2) y2 (by linarith)
        refine ⟨⟨x, (hmemc x).2 (Or.inl hx)⟩, Subtype.ext ?_⟩
        show g x = y
        rw [gI x hx, hpos]
        simp only [Fin.zero_eta] at hi
        ext j
        fin_cases j
        · simp [fs, hi]
        · simp [fs]; linarith
        · simp [fs]
      · refine ⟨⟨(1 - y 0) • bv (u k) + y 0 • bv (c 0) , (hmemc _).2 (Or.inr (Or.inr
          ⟨y 0, y0, by linarith, rfl⟩))⟩, Subtype.ext ?_⟩
        simp only [Fin.mk_one] at hi
        show g _ = y
        rw [gIII]
        ext j
        fin_cases j
        · simp [fs]
        · simp [fs, hi]
        · simp [fs]; linarith
      · refine ⟨⟨(1 - y 1) • bv (c 0) + y 1 • bv (u 0), (hmemc _).2 (Or.inr (Or.inl
          ⟨y 1, y1, by linarith, rfl⟩))⟩, Subtype.ext ?_⟩
        simp only [Fin.reduceFinMk] at hi
        show g _ = y
        rw [gII]
        ext j
        fin_cases j
        · simp [fs]; linarith
        · simp [fs]
        · simp [fs, hi]
  refine plEquiv_of_affine _ _ (canon_faces_finite _) (std_faces_finite3 _)
    (canon_card_le _ ?_) g (Equiv.ofBijective f hf) (fun x => rfl)
  intro σ hσ
  simp only [cycL, List.mem_cons] at hσ
  rcases hσ with rfl | rfl | hσ
  · exact Finset.card_le_two
  · exact Finset.card_le_two
  · exact pathL_card _ k σ hσ

end Cap

end

noncomputable section
open scoped Classical
open Geometry Geometry.SimplicialComplex Set

namespace Cap

lemma canon_congr {N : ℕ} (L L' : List (Finset (Fin N))) (h : ∀ σ, σ ∈ L ↔ σ ∈ L') :
    canon L = canon L' := by
  apply SimplicialComplex.ext
  ext s
  simp only [mem_canon_faces, absFaces, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨h1, σ, hσ, h2⟩, rfl⟩; exact ⟨t, ⟨h1, σ, (h σ).1 hσ, h2⟩, rfl⟩
  · rintro ⟨t, ⟨h1, σ, hσ, h2⟩, rfl⟩; exact ⟨t, ⟨h1, σ, (h σ).2 hσ, h2⟩, rfl⟩

def linkL {N : ℕ} (L : List (Finset (Fin N))) (v : Fin N) : List (Finset (Fin N)) :=
  (L.filter (fun σ => v ∈ σ)).map (fun σ => σ.erase v)

lemma link_canon {N : ℕ} (L : List (Finset (Fin N))) (v : Fin N) :
    (canon L).link {bv v} = canon (linkL L v) := by
  apply SimplicialComplex.ext
  ext s
  show (s ∈ (canon L).faces ∧ Disjoint {bv v} s ∧ {bv v} ∪ s ∈ (canon L).faces) ↔ _
  simp only [mem_canon_faces, absFaces, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨t, ⟨htne, -⟩, rfl⟩, hdisj, t', ⟨-, σ, hσ, ht'σ⟩, heq⟩
    have hvt : v ∉ t := by
      intro hv
      exact Finset.disjoint_singleton_left.1 hdisj (Finset.mem_map_of_mem _ hv)
    have hsub : insert v t ⊆ σ := by
      intro i hi
      have : bv i ∈ ({bv v} ∪ t.map bvEmb : Finset (E N)) := by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · simp
        · exact Finset.mem_union_right _ (Finset.mem_map_of_mem bvEmb hi)
      rw [heq] at this
      obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 this
      rw [← bv_inj hji]; exact ht'σ hj
    refine ⟨t, ⟨htne, σ.erase v, ?_, ?_⟩, rfl⟩
    · simp only [linkL, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨σ, ⟨hσ, hsub (Finset.mem_insert_self _ _)⟩, rfl⟩
    · intro i hi
      exact Finset.mem_erase.2 ⟨fun h => hvt (h ▸ hi), hsub (Finset.mem_insert_of_mem hi)⟩
  · rintro ⟨t, ⟨htne, σ', hσ', htσ'⟩, rfl⟩
    simp only [linkL, List.mem_map, List.mem_filter, decide_eq_true_eq] at hσ'
    obtain ⟨σ, ⟨hσ, hvσ⟩, rfl⟩ := hσ'
    have hts : t ⊆ σ := fun i hi => Finset.mem_of_mem_erase (htσ' hi)
    have hvt : v ∉ t := fun hv => Finset.notMem_erase v σ (htσ' hv)
    refine ⟨⟨t, ⟨htne, σ, hσ, hts⟩, rfl⟩, ?_, insert v t, ⟨Finset.insert_nonempty _ _, σ, hσ, ?_⟩, ?_⟩
    · rw [Finset.disjoint_singleton_left]
      intro h
      obtain ⟨j, hj, hjv⟩ := Finset.mem_map.1 h
      exact hvt (bv_inj hjv ▸ hj)
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hvσ
      · exact hts hi
    · rw [Finset.map_insert]; rfl

lemma vertices_canon {N : ℕ} (L : List (Finset (Fin N))) (x : E N) (hx : x ∈ (canon L).vertices) :
    ∃ v, x = bv v := by
  rw [SimplicialComplex.mem_vertices, mem_canon_faces] at hx
  obtain ⟨t, -, ht⟩ := hx
  have : x ∈ t.map bvEmb := by rw [← ht]; simp
  obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 this
  exact ⟨v, rfl⟩

def lk {N : ℕ} (ℓ : List (Fin N)) (d : Fin N) : ℕ → Fin N := fun j => ℓ.getD j d

lemma lk_injOn {N : ℕ} (ℓ : List (Fin N)) (d : Fin N) (h : ℓ.Nodup) (m : ℕ) (hm : m < ℓ.length) :
    Set.InjOn (lk ℓ d) (Set.Iic m) := by
  intro a ha b hb hab
  have ha' : a < ℓ.length := lt_of_le_of_lt ha hm
  have hb' : b < ℓ.length := lt_of_le_of_lt hb hm
  simp only [lk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha',
    List.getElem?_eq_getElem hb', Option.getD_some] at hab
  exact (List.Nodup.getElem_inj_iff h).1 hab

theorem canon_isManifold {N : ℕ} (L : List (Finset (Fin N))) (d : Fin N)
    (data : Fin N → Bool × List (Fin N))
    (h : ∀ v, (data v).2.Nodup ∧
      ((data v).1 = true → 3 ≤ (data v).2.length ∧
        (linkL L v).Perm (cycL (lk (data v).2 d) ((data v).2.length - 2))) ∧
      ((data v).1 = false → 2 ≤ (data v).2.length ∧
        (linkL L v).Perm (pathL (lk (data v).2 d) ((data v).2.length - 1)))) :
    (canon L).IsCombinatorialManifoldWithBoundary 2 := by
  refine ⟨canon_faces_finite L, fun x hx => ?_⟩
  obtain ⟨v, rfl⟩ := vertices_canon L x hx
  show ((canon L).link {bv v}).IsCombinatorialSphere 1 ∨ ((canon L).link {bv v}).IsCombinatorialBall 1
  rw [link_canon]
  obtain ⟨hnd, hc, hp⟩ := h v
  cases hb : (data v).1
  · right
    obtain ⟨hlen, hperm⟩ := hp hb
    rw [canon_congr _ _ (fun σ => hperm.mem_iff)]
    exact path_isBall _ _ (by omega) (lk_injOn _ d hnd _ (by omega))
  · left
    obtain ⟨hlen, hperm⟩ := hc hb
    rw [canon_congr _ _ (fun σ => hperm.mem_iff)]
    refine cycle_isSphere _ _ (by omega) ?_
    have : (data v).2.length - 2 + 1 < (data v).2.length := by omega
    exact lk_injOn _ d hnd _ this

end Cap

end

noncomputable section

namespace Cap

/-- the sign function: computable -/
def sgn3 {N : ℕ} (L : List (Finset (Fin N))) (pz : Fin N → ℤ × ℤ) (i j k : Fin N) : ℤ :=
  if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ σ ∈ L, ({i, j, k} : Finset (Fin N)) ⊆ σ then
    Int.sign (((pz j).1 - (pz i).1) * ((pz k).2 - (pz i).2) -
      ((pz j).2 - (pz i).2) * ((pz k).1 - (pz i).1))
  else 0

def sgn {N : ℕ} (L : List (Finset (Fin N))) (pz : Fin N → ℤ × ℤ) (p : Fin 3 → Fin N) : ℤ :=
  sgn3 L pz (p 0) (p 1) (p 2)

/-- the decidable conditions on a sign function -/
def SgnOK {N : ℕ} (L : List (Finset (Fin N))) (pz : Fin N → ℤ × ℤ) : Prop :=
  ∀ j k i : Fin N,
    ((i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ σ ∈ L, ({i, j, k} : Finset (Fin N)) ⊆ σ) → sgn3 L pz i j k ≠ 0) ∧
    (sgn3 L pz i j k ≠ 0 → ∀ b : Fin N, b ≠ i → sgn3 L pz b j k ≠ 0 →
      sgn3 L pz i j k = - sgn3 L pz b j k)

instance {N : ℕ} (L : List (Finset (Fin N))) (pz : Fin N → ℤ × ℤ) : Decidable (SgnOK L pz) := by
  unfold SgnOK; infer_instance

end Cap

open scoped Classical
open Geometry Geometry.SimplicialComplex Set

namespace Cap

lemma fin3_eta {α : Type*} (p : Fin 3 → α) : p = ![p 0, p 1, p 2] := by
  funext i; fin_cases i <;> rfl

lemma sgn_ne_zero {N : ℕ} {L : List (Finset (Fin N))} {pz : Fin N → ℤ × ℤ} {p : Fin 3 → Fin N}
    (h : sgn L pz p ≠ 0) :
    p 0 ≠ p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2 ∧ ∃ σ ∈ L, ({p 0, p 1, p 2} : Finset (Fin N)) ⊆ σ := by
  by_contra hc
  exact h (by rw [sgn, sgn3, if_neg hc])

lemma sgn3_range {N : ℕ} (L : List (Finset (Fin N))) (pz : Fin N → ℤ × ℤ) (i j k : Fin N) :
    sgn3 L pz i j k = 0 ∨ sgn3 L pz i j k = 1 ∨ sgn3 L pz i j k = -1 := by
  unfold sgn3
  split_ifs
  · rcases lt_trichotomy (((pz j).1 - (pz i).1) * ((pz k).2 - (pz i).2) -
      ((pz j).2 - (pz i).2) * ((pz k).1 - (pz i).1)) 0 with h | h | h
    · exact Or.inr (Or.inr (Int.sign_eq_neg_one_of_neg h))
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr (Or.inl (Int.sign_eq_one_of_pos h))
  · exact Or.inl rfl

lemma sgn3_swap01 {N : ℕ} (L : List (Finset (Fin N))) (pz : Fin N → ℤ × ℤ) (i j k : Fin N) :
    sgn3 L pz j i k = - sgn3 L pz i j k := by
  unfold sgn3
  have hs : ({j, i, k} : Finset (Fin N)) = {i, j, k} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  by_cases hc : i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ σ ∈ L, ({i, j, k} : Finset (Fin N)) ⊆ σ
  · rw [if_pos hc, if_pos ⟨hc.1.symm, hc.2.2.1, hc.2.1, by rw [hs]; exact hc.2.2.2⟩, ← Int.sign_neg]
    congr 1; ring
  · rw [if_neg hc, if_neg (fun h => hc ⟨h.1.symm, h.2.2.1, h.2.1, by rw [← hs]; exact h.2.2.2⟩), neg_zero]

lemma sgn3_swap12 {N : ℕ} (L : List (Finset (Fin N))) (pz : Fin N → ℤ × ℤ) (i j k : Fin N) :
    sgn3 L pz i k j = - sgn3 L pz i j k := by
  unfold sgn3
  have hs : ({i, k, j} : Finset (Fin N)) = {i, j, k} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  by_cases hc : i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ σ ∈ L, ({i, j, k} : Finset (Fin N)) ⊆ σ
  · rw [if_pos hc, if_pos ⟨hc.2.1, hc.1, hc.2.2.1.symm, by rw [hs]; exact hc.2.2.2⟩, ← Int.sign_neg]
    congr 1; ring
  · rw [if_neg hc, if_neg (fun h => hc ⟨h.2.1, h.1, h.2.2.1.symm, by rw [← hs]; exact h.2.2.2⟩), neg_zero]

lemma sgn3_swap02 {N : ℕ} (L : List (Finset (Fin N))) (pz : Fin N → ℤ × ℤ) (i j k : Fin N) :
    sgn3 L pz k j i = - sgn3 L pz i j k := by
  rw [sgn3_swap01, sgn3_swap12, sgn3_swap01, neg_neg]

lemma image_bv_comp {N : ℕ} (p : Fin 3 → Fin N) :
    (Finset.univ.image (bv ∘ p) : Finset (E N)) = ({p 0, p 1, p 2} : Finset (Fin N)).map bvEmb := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, Finset.mem_map,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨p 0, Or.inl rfl, rfl⟩
    · exact ⟨p 1, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨p 2, Or.inr (Or.inr rfl), rfl⟩
  · rintro ⟨j, rfl | rfl | rfl, rfl⟩
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

lemma orderedFace_iff {N : ℕ} (L : List (Finset (Fin N))) (p : Fin 3 → Fin N) :
    (canon L).IsOrderedFace (bv ∘ p) ↔
      (p 0 ≠ p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2 ∧ ∃ σ ∈ L, ({p 0, p 1, p 2} : Finset (Fin N)) ⊆ σ) := by
  unfold SimplicialComplex.IsOrderedFace
  rw [image_bv_comp, mem_canon_faces]
  constructor
  · rintro ⟨hinj, t, ⟨-, σ, hσ, hts⟩, ht⟩
    have hp : Function.Injective p := fun a b hab => hinj (by simp [hab])
    refine ⟨hp.ne (by decide), hp.ne (by decide), hp.ne (by decide), σ, hσ, ?_⟩
    rw [Finset.map_inj.1 ht]; exact hts
  · rintro ⟨h01, h02, h12, σ, hσ, hsub⟩
    refine ⟨bv_inj.comp ?_, _, ⟨⟨p 0, by simp⟩, σ, hσ, hsub⟩, rfl⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; simp_all)

/-- value of the orientation -/
def oFun {N : ℕ} (L : List (Finset (Fin N))) (pz : Fin N → ℤ × ℤ) (f : Fin 3 → E N) : ℤ :=
  if h : ∃ p : Fin 3 → Fin N, f = bv ∘ p then sgn L pz h.choose else 0

lemma oFun_bv {N : ℕ} (L : List (Finset (Fin N))) (pz : Fin N → ℤ × ℤ) (p : Fin 3 → Fin N) :
    oFun L pz (bv ∘ p) = sgn L pz p := by
  have h : ∃ q : Fin 3 → Fin N, bv ∘ p = bv ∘ q := ⟨p, rfl⟩
  rw [oFun, dif_pos h]
  congr 1
  funext i
  exact (bv_inj (congrFun h.choose_spec i)).symm

lemma oFun_ne_zero {N : ℕ} {L : List (Finset (Fin N))} {pz : Fin N → ℤ × ℤ} {f : Fin 3 → E N}
    (h : oFun L pz f ≠ 0) : ∃ p : Fin 3 → Fin N, f = bv ∘ p ∧ sgn L pz p = oFun L pz f := by
  by_cases hp : ∃ p : Fin 3 → Fin N, f = bv ∘ p
  · obtain ⟨p, rfl⟩ := hp
    exact ⟨p, rfl, (oFun_bv L pz p).symm⟩
  · exact absurd (by rw [oFun, dif_neg hp]) h

lemma sgn_swap {N : ℕ} (L : List (Finset (Fin N))) (pz : Fin N → ℤ × ℤ)
    (p : Fin 3 → Fin N) (x y : Fin 3) (hxy : x ≠ y) :
    sgn L pz (p ∘ Equiv.swap x y) = - sgn L pz p := by
  have h1 := sgn3_swap01 L pz (p 0) (p 1) (p 2)
  have h2 := sgn3_swap12 L pz (p 0) (p 1) (p 2)
  have h3 := sgn3_swap02 L pz (p 0) (p 1) (p 2)
  unfold sgn
  fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | skip
  · exact h1
  · exact h3
  · exact h1
  · exact h2
  · exact h3
  · exact h2

lemma sgn_perm {N : ℕ} (L : List (Finset (Fin N))) (pz : Fin N → ℤ × ℤ)
    (σ : Equiv.Perm (Fin 3)) : ∀ p : Fin 3 → Fin N,
    sgn L pz (p ∘ σ) = (Equiv.Perm.sign σ : ℤ) * sgn L pz p := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro p; simp
  | swap_mul f x y hxy ih =>
    intro p
    have : p ∘ ⇑(Equiv.swap x y * f) = (p ∘ Equiv.swap x y) ∘ f := by
      funext i; simp
    rw [this, ih, sgn_swap L pz p x y hxy, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy]
    push_cast; ring

def canonOrientation {N : ℕ} (L : List (Finset (Fin N))) (pz : Fin N → ℤ × ℤ) (hok : SgnOK L pz) :
    (canon L).Orientation 2 where
  toFun := oFun L pz
  toFun_eq_zero f hf := by
    by_contra h
    obtain ⟨p, rfl, hp⟩ := oFun_ne_zero h
    exact hf ((orderedFace_iff L p).2 (sgn_ne_zero (by rw [hp]; exact h)))
  toFun_eq_one_or f hf := by
    by_cases hp : ∃ p : Fin 3 → Fin N, f = bv ∘ p
    · obtain ⟨p, rfl⟩ := hp
      rw [oFun_bv]
      have h2 := (hok (p 1) (p 2) (p 0)).1
      rcases sgn3_range L pz (p 0) (p 1) (p 2) with h | h | h
      · exact absurd h (h2 ((orderedFace_iff L p).1 hf))
      · exact Or.inl h
      · exact Or.inr h
    · exfalso
      have hmem := hf.2
      rw [mem_canon_faces] at hmem
      obtain ⟨t, -, ht⟩ := hmem
      have : ∀ i, ∃ j, f i = bv j := fun i => by
        have : f i ∈ t.map bvEmb := by rw [← ht]; simp
        obtain ⟨j, -, hj⟩ := Finset.mem_map.1 this
        exact ⟨j, hj.symm⟩
      choose p hp' using this
      exact hp ⟨p, funext hp'⟩
  toFun_comp_perm f σ := by
    by_cases hp : ∃ p : Fin 3 → Fin N, f = bv ∘ p
    · obtain ⟨p, rfl⟩ := hp
      rw [Function.comp_assoc, oFun_bv, oFun_bv, sgn_perm L pz]
    · have h1 : oFun L pz f = 0 := by rw [oFun, dif_neg hp]
      have h2 : ¬ ∃ p : Fin 3 → Fin N, f ∘ σ = bv ∘ p := by
        rintro ⟨p, hp'⟩
        refine hp ⟨p ∘ σ.symm, ?_⟩
        funext i
        have := congrFun hp' (σ.symm i)
        simpa using this
      rw [h1, oFun, dif_neg h2, mul_zero]
  opposite a b g hab _ ha hb := by
    have hex : ∀ (c : E N), (canon L).IsOrderedFace (Fin.cons c g : Fin 3 → E N) →
        ∃ p : Fin 3 → Fin N, (Fin.cons c g : Fin 3 → E N) = bv ∘ p := by
      intro c hc
      have hmem := hc.2
      rw [mem_canon_faces] at hmem
      obtain ⟨t, -, ht⟩ := hmem
      have : ∀ i, ∃ j, (Fin.cons c g : Fin 3 → E N) i = bv j := fun i => by
        have : (Fin.cons c g : Fin 3 → E N) i ∈ t.map bvEmb := by rw [← ht]; simp
        obtain ⟨j, -, hj⟩ := Finset.mem_map.1 this
        exact ⟨j, hj.symm⟩
      choose p hp' using this
      exact ⟨p, funext hp'⟩
    obtain ⟨p, hp⟩ := hex a ha
    obtain ⟨q, hq⟩ := hex b hb
    have h1 : p 1 = q 1 := bv_inj (by
      have e1 := congrFun hp 1; have e2 := congrFun hq 1
      simp only [Function.comp_apply] at e1 e2
      rw [← e1, ← e2]; rfl)
    have h2 : p 2 = q 2 := bv_inj (by
      have e1 := congrFun hp 2; have e2 := congrFun hq 2
      simp only [Function.comp_apply] at e1 e2
      rw [← e1, ← e2]; rfl)
    have h0 : q 0 ≠ p 0 := by
      intro h
      apply hab
      have e1 := congrFun hp 0; have e2 := congrFun hq 0
      simp only [Function.comp_apply, Fin.cons_zero] at e1 e2
      rw [e1, e2, h]
    have hpne : sgn L pz p ≠ 0 := by
      rw [hp] at ha
      exact (hok (p 1) (p 2) (p 0)).1 ((orderedFace_iff L p).1 ha)
    have hqne : sgn L pz q ≠ 0 := by
      rw [hq] at hb
      exact (hok (q 1) (q 2) (q 0)).1 ((orderedFace_iff L q).1 hb)
    show oFun L pz _ = - oFun L pz _
    rw [hp, hq, oFun_bv, oFun_bv]
    have := (hok (p 1) (p 2) (p 0)).2 hpne (q 0) h0 (by rw [h1, h2]; exact hqne)
    unfold sgn
    rw [this, h1, h2]

end Cap

end

noncomputable section

namespace Cap

def tri {N : ℕ} (t : Fin N × Fin N × Fin N) : Finset (Fin N) := {t.1, t.2.1, t.2.2}

def detZ {N : ℕ} (pz : Fin N → ℤ × ℤ) (t : Fin N × Fin N × Fin N) : ℤ :=
  ((pz t.2.1).1 - (pz t.1).1) * ((pz t.2.2).2 - (pz t.1).2) -
    ((pz t.2.1).2 - (pz t.1).2) * ((pz t.2.2).1 - (pz t.1).1)

def sepCheck {N : ℕ} (pz : Fin N → ℤ × ℤ) (certs : List (ℤ × ℤ × ℤ))
    (s t : Fin N × Fin N × Fin N) : Prop :=
  ∃ m ∈ certs, (∀ i ∈ [s.1, s.2.1, s.2.2], m.1 * (pz i).1 + m.2.1 * (pz i).2 ≤ m.2.2) ∧
    ∀ j ∈ [t.1, t.2.1, t.2.2], m.2.2 ≤ m.1 * (pz j).1 + m.2.1 * (pz j).2 ∧
      (j ∉ [s.1, s.2.1, s.2.2] → m.2.2 < m.1 * (pz j).1 + m.2.1 * (pz j).2)

def TilingOK {N : ℕ} (pz : Fin N → ℤ × ℤ) (certs : List (ℤ × ℤ × ℤ))
    (TL : List (Fin N × Fin N × Fin N)) : Prop :=
  (∀ t ∈ TL, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ 0 < detZ pz t) ∧
    ∀ s ∈ TL, ∀ t ∈ TL, sepCheck pz certs s t ∨ sepCheck pz certs t s

def sepB {N : ℕ} (pz : Fin N → ℤ × ℤ) (certs : List (ℤ × ℤ × ℤ))
    (s t : Fin N × Fin N × Fin N) : Bool :=
  certs.any fun m =>
    ([s.1, s.2.1, s.2.2].all fun i => decide (m.1 * (pz i).1 + m.2.1 * (pz i).2 ≤ m.2.2)) &&
    [t.1, t.2.1, t.2.2].all fun j => decide (m.2.2 ≤ m.1 * (pz j).1 + m.2.1 * (pz j).2) &&
      (decide (j ∈ [s.1, s.2.1, s.2.2]) || decide (m.2.2 < m.1 * (pz j).1 + m.2.1 * (pz j).2))

lemma sep_of_bool {N : ℕ} (pz : Fin N → ℤ × ℤ) (certs : List (ℤ × ℤ × ℤ))
    (s t : Fin N × Fin N × Fin N) (h : sepB pz certs s t = true) : sepCheck pz certs s t := by
  simp only [sepB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨m, hm, h1, h2⟩ := h
  refine ⟨m, hm, h1, fun j hj => ⟨(h2 j hj).1, fun hn => ?_⟩⟩
  rcases (h2 j hj).2 with h' | h'
  · exact absurd h' hn
  · exact h'

def tilingB {N : ℕ} (pz : Fin N → ℤ × ℤ) (certs : List (ℤ × ℤ × ℤ))
    (TL : List (Fin N × Fin N × Fin N)) : Bool :=
  (TL.all fun t => decide (t.1 ≠ t.2.1) && decide (t.1 ≠ t.2.2) && decide (t.2.1 ≠ t.2.2) &&
    decide (0 < detZ pz t)) &&
  TL.all fun s => TL.all fun t => sepB pz certs s t || sepB pz certs t s

theorem tilingOK_of_bool {N : ℕ} (pz : Fin N → ℤ × ℤ) (certs : List (ℤ × ℤ × ℤ))
    (TL : List (Fin N × Fin N × Fin N)) (h : tilingB pz certs TL = true) : TilingOK pz certs TL := by
  simp only [tilingB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at h
  refine ⟨fun t ht => ?_, fun s hs t ht => ?_⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h.1 t ht
    exact ⟨h1, h2, h3, h4⟩
  · rcases h.2 s hs t ht with h' | h'
    · exact Or.inl (sep_of_bool _ _ _ _ h')
    · exact Or.inr (sep_of_bool _ _ _ _ h')

end Cap

open scoped Classical
open Geometry Geometry.SimplicialComplex Set

namespace Cap

def Ul {N : ℕ} (pz : Fin N → ℤ × ℤ) : E N →ₗ[ℝ] ℝ := ∑ i, ((pz i).1 : ℝ) • coordL i
def Vl {N : ℕ} (pz : Fin N → ℤ × ℤ) : E N →ₗ[ℝ] ℝ := ∑ i, ((pz i).2 : ℝ) • coordL i

lemma Ul_apply {N : ℕ} (pz : Fin N → ℤ × ℤ) (x : E N) : Ul pz x = ∑ i, ((pz i).1 : ℝ) * x i := by
  simp [Ul, LinearMap.sum_apply]
lemma Vl_apply {N : ℕ} (pz : Fin N → ℤ × ℤ) (x : E N) : Vl pz x = ∑ i, ((pz i).2 : ℝ) * x i := by
  simp [Vl, LinearMap.sum_apply]
lemma Ul_bv {N : ℕ} (pz : Fin N → ℤ × ℤ) (i : Fin N) : Ul pz (bv i) = (pz i).1 := by
  simp [Ul_apply, bv_apply]
lemma Vl_bv {N : ℕ} (pz : Fin N → ℤ × ℤ) (i : Fin N) : Vl pz (bv i) = (pz i).2 := by
  simp [Vl_apply, bv_apply]

lemma hull3 {N : ℕ} {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : E N) :
    x ∈ hullSet {i, j, k} ↔ ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      x = a • bv i + b • bv j + c • bv k := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    have hsum : x i + x j + x k = 1 := by
      rw [← h1, ← Finset.sum_subset (Finset.subset_univ ({i, j, k} : Finset (Fin N)))
        (fun l _ hl => h2 l hl), Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]
      ring
    refine ⟨x i, x j, x k, h0 i, h0 j, h0 k, hsum, ?_⟩
    ext l
    simp only [PiLp.add_apply, PiLp.smul_apply, bv_apply, smul_eq_mul]
    by_cases hli : l = i
    · subst hli; simp [hij, hik]
    · by_cases hlj : l = j
      · subst hlj; simp [hli, hjk]
      · by_cases hlk : l = k
        · subst hlk; simp [hli, hlj]
        · simp [hli, hlj, hlk]; exact h2 l (by simp [hli, hlj, hlk])
  · rintro ⟨a, b, c, ha, hb, hc, habc, rfl⟩
    refine ⟨fun l => ?_, ?_, fun l hl => ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, bv_apply, smul_eq_mul]
      split_ifs <;> positivity
    · simp only [PiLp.add_apply, PiLp.smul_apply, bv_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      simp [habc]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [bv_apply, hl.1, hl.2.1, hl.2.2]

lemma tri_unique {N : ℕ} (pz : Fin N → ℤ × ℤ) (t : Fin N × Fin N × Fin N)
    (h1 : t.1 ≠ t.2.1) (h2 : t.1 ≠ t.2.2) (h3 : t.2.1 ≠ t.2.2) (hD : detZ pz t ≠ 0)
    (x y : E N) (hx : x ∈ hullSet (tri t)) (hy : y ∈ hullSet (tri t))
    (hU : Ul pz x = Ul pz y) (hV : Vl pz x = Vl pz y) : x = y := by
  obtain ⟨a, b, c, -, -, -, habc, rfl⟩ := (hull3 h1 h2 h3 x).1 hx
  obtain ⟨a', b', c', -, -, -, habc', rfl⟩ := (hull3 h1 h2 h3 y).1 hy
  simp only [map_add, map_smul, Ul_bv, Vl_bv, smul_eq_mul] at hU hV
  have hD' : ((detZ pz t : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
  simp only [detZ] at hD'
  push_cast at hD'
  have hb : b = b' := by
    have : (b - b') * ((((pz t.2.1).1:ℝ) - (pz t.1).1) * ((pz t.2.2).2 - (pz t.1).2) -
        ((pz t.2.1).2 - (pz t.1).2) * ((pz t.2.2).1 - (pz t.1).1)) = 0 := by
      linear_combination (((pz t.2.2).2:ℝ) - (pz t.1).2) * hU - (((pz t.2.2).1:ℝ) - (pz t.1).1) * hV
        - ((((pz t.2.2).2:ℝ) - (pz t.1).2) * (pz t.1).1 - (((pz t.2.2).1:ℝ) - (pz t.1).1) * (pz t.1).2)
          * (habc - habc')
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hD'
  have hc : c = c' := by
    have : (c - c') * ((((pz t.2.1).1:ℝ) - (pz t.1).1) * ((pz t.2.2).2 - (pz t.1).2) -
        ((pz t.2.1).2 - (pz t.1).2) * ((pz t.2.2).1 - (pz t.1).1)) = 0 := by
      linear_combination (((pz t.2.1).1:ℝ) - (pz t.1).1) * hV - (((pz t.2.1).2:ℝ) - (pz t.1).2) * hU
        - ((((pz t.2.1).1:ℝ) - (pz t.1).1) * (pz t.1).2 - (((pz t.2.1).2:ℝ) - (pz t.1).2) * (pz t.1).1)
          * (habc - habc')
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hD'
  have ha : a = a' := by linarith
  rw [ha, hb, hc]

lemma sep_support {N : ℕ} (pz : Fin N → ℤ × ℤ) (certs : List (ℤ × ℤ × ℤ))
    (s t : Fin N × Fin N × Fin N) (h : sepCheck pz certs s t)
    (x y : E N) (hx : x ∈ hullSet (tri s)) (hy : y ∈ hullSet (tri t))
    (hU : Ul pz x = Ul pz y) (hV : Vl pz x = Vl pz y) : y ∈ hullSet (tri s) := by
  obtain ⟨m, -, hs, ht⟩ := h
  set w : Fin N → ℝ := fun l => (m.1:ℝ) * (pz l).1 + m.2.1 * (pz l).2 - m.2.2 with hw
  have hMx : ∑ l, x l * w l ≤ 0 := by
    apply Finset.sum_nonpos
    intro l _
    by_cases hl : l ∈ tri s
    · have : l ∈ [s.1, s.2.1, s.2.2] := by simpa [tri] using hl
      have h' := hs l this
      have h'' : (m.1:ℝ) * (pz l).1 + m.2.1 * (pz l).2 ≤ m.2.2 := by exact_mod_cast h'
      exact mul_nonpos_of_nonneg_of_nonpos (hx.1 l) (by simp only [hw]; linarith)
    · rw [hx.2.2 l hl, zero_mul]
  have hMy0 : ∀ l, 0 ≤ y l * w l := by
    intro l
    by_cases hl : l ∈ tri t
    · have : l ∈ [t.1, t.2.1, t.2.2] := by simpa [tri] using hl
      have h' := (ht l this).1
      have h'' : (m.2.2:ℝ) ≤ (m.1:ℝ) * (pz l).1 + m.2.1 * (pz l).2 := by exact_mod_cast h'
      exact mul_nonneg (hy.1 l) (by simp only [hw]; linarith)
    · rw [hy.2.2 l hl, zero_mul]
  have hxy : ∑ l, x l * w l = ∑ l, y l * w l := by
    have e : ∀ z : E N, z ∈ hullSet (tri s) ∨ z ∈ hullSet (tri t) →
        ∑ l, z l * w l = m.1 * Ul pz z + m.2.1 * Vl pz z - m.2.2 := by
      intro z hz
      have hz1 : ∑ l, z l = 1 := by rcases hz with hz | hz <;> exact hz.2.1
      rw [Ul_apply, Vl_apply, Finset.mul_sum, Finset.mul_sum]
      have : (m.2.2 : ℝ) = ∑ l, z l * m.2.2 := by rw [← Finset.sum_mul, hz1, one_mul]
      rw [this, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _; simp only [hw]; ring
    rw [e x (Or.inl hx), e y (Or.inr hy), hU, hV]
  have hzero : ∀ l, y l * w l = 0 := by
    have hsum : ∑ l, y l * w l = 0 := le_antisymm (hxy ▸ hMx) (Finset.sum_nonneg fun l _ => hMy0 l)
    intro l
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hMy0 l)).1 hsum l (Finset.mem_univ l)
  refine ⟨hy.1, hy.2.1, fun l hl => ?_⟩
  by_cases hlt : l ∈ tri t
  · have hmem : l ∈ [t.1, t.2.1, t.2.2] := by simpa [tri] using hlt
    have hnot : l ∉ [s.1, s.2.1, s.2.2] := by simpa [tri] using hl
    have h' := (ht l hmem).2 hnot
    have h'' : (m.2.2:ℝ) < (m.1:ℝ) * (pz l).1 + m.2.1 * (pz l).2 := by exact_mod_cast h'
    have hwpos : 0 < w l := by simp only [hw]; linarith
    rcases mul_eq_zero.1 (hzero l) with h0 | h0
    · exact h0
    · exact absurd h0 hwpos.ne'
  · exact hy.2.2 l hlt

theorem tiling_inj {N : ℕ} (pz : Fin N → ℤ × ℤ) (certs : List (ℤ × ℤ × ℤ))
    (TL : List (Fin N × Fin N × Fin N)) (h : TilingOK pz certs TL) (x y : E N)
    (hx : x ∈ (canon (TL.map tri)).space) (hy : y ∈ (canon (TL.map tri)).space)
    (hU : Ul pz x = Ul pz y) (hV : Vl pz x = Vl pz y) : x = y := by
  rw [mem_canon_space] at hx hy
  obtain ⟨σ, hσ, hx⟩ := hx
  obtain ⟨τ, hτ, hy⟩ := hy
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hσ
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hτ
  rcases h.2 s hs t ht with hst | hts
  · obtain ⟨h1, h2, h3, hD⟩ := h.1 s hs
    exact tri_unique pz s h1 h2 h3 hD.ne' x y hx (sep_support pz certs s t hst x y hx hy hU hV) hU hV
  · obtain ⟨h1, h2, h3, hD⟩ := h.1 t ht
    exact tri_unique pz t h1 h2 h3 hD.ne' x y
      (sep_support pz certs t s hts y x hy hx hU.symm hV.symm) hy hU hV

/-- edge function -/
def edgeFn {N : ℕ} (pz : Fin N → ℤ × ℤ) (i j : Fin N) (u v : ℝ) : ℝ :=
  (((pz j).1:ℝ) - (pz i).1) * (v - (pz i).2) - (((pz j).2:ℝ) - (pz i).2) * (u - (pz i).1)

def InTri {N : ℕ} (pz : Fin N → ℤ × ℤ) (t : Fin N × Fin N × Fin N) (u v : ℝ) : Prop :=
  0 ≤ edgeFn pz t.1 t.2.1 u v ∧ 0 ≤ edgeFn pz t.2.1 t.2.2 u v ∧ 0 ≤ edgeFn pz t.2.2 t.1 u v

theorem tiling_surj {N : ℕ} (pz : Fin N → ℤ × ℤ) (certs : List (ℤ × ℤ × ℤ))
    (TL : List (Fin N × Fin N × Fin N)) (h : TilingOK pz certs TL) (u v : ℝ)
    (t : Fin N × Fin N × Fin N) (ht : t ∈ TL) (hin : InTri pz t u v) :
    ∃ x ∈ hullSet (tri t), Ul pz x = u ∧ Vl pz x = v := by
  obtain ⟨h1, h2, h3, hD⟩ := h.1 t ht
  have hD' : (0:ℝ) < ((detZ pz t : ℤ) : ℝ) := by exact_mod_cast hD
  set D : ℝ := ((detZ pz t : ℤ) : ℝ) with hDdef
  have hDe : D = (((pz t.2.1).1:ℝ) - (pz t.1).1) * ((pz t.2.2).2 - (pz t.1).2) -
      ((pz t.2.1).2 - (pz t.1).2) * ((pz t.2.2).1 - (pz t.1).1) := by
    simp only [hDdef, detZ]; push_cast; ring
  obtain ⟨e1, e2, e3⟩ := hin
  refine ⟨(edgeFn pz t.2.1 t.2.2 u v / D) • bv t.1 + (edgeFn pz t.2.2 t.1 u v / D) • bv t.2.1 +
    (edgeFn pz t.1 t.2.1 u v / D) • bv t.2.2, (hull3 h1 h2 h3 _).2 ⟨_, _, _, by positivity,
      by positivity, by positivity, ?_, rfl⟩, ?_, ?_⟩
  · rw [← add_div, ← add_div, div_eq_one_iff_eq hD'.ne', hDe]
    simp only [edgeFn]; ring
  · simp only [map_add, map_smul, Ul_bv, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
      div_eq_iff hD'.ne', hDe]
    simp only [edgeFn]; ring
  · simp only [map_add, map_smul, Vl_bv, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
      div_eq_iff hD'.ne', hDe]
    simp only [edgeFn]; ring

end Cap

end

noncomputable section

namespace Cap

def mem3 {N : ℕ} (i : Fin N) (t : Fin N × Fin N × Fin N) : Bool :=
  i == t.1 || i == t.2.1 || i == t.2.2

def condB {N : ℕ} (TL : List (Fin N × Fin N × Fin N)) (i j k : Fin N) : Bool :=
  i != j && i != k && j != k && TL.any fun t => mem3 i t && mem3 j t && mem3 k t

def sgnB {N : ℕ} (TL : List (Fin N × Fin N × Fin N)) (pz : Fin N → ℤ × ℤ) (i j k : Fin N) : ℤ :=
  if condB TL i j k then
    Int.sign (((pz j).1 - (pz i).1) * ((pz k).2 - (pz i).2) -
      ((pz j).2 - (pz i).2) * ((pz k).1 - (pz i).1))
  else 0

def sgnOKB {N : ℕ} (TL : List (Fin N × Fin N × Fin N)) (pz : Fin N → ℤ × ℤ) : Bool :=
  (List.finRange N).all fun j => (List.finRange N).all fun k => (List.finRange N).all fun i =>
    (!condB TL i j k || sgnB TL pz i j k != 0) &&
    (sgnB TL pz i j k == 0 || (List.finRange N).all fun b =>
      b == i || sgnB TL pz b j k == 0 || sgnB TL pz i j k == - sgnB TL pz b j k)

lemma condB_iff {N : ℕ} (TL : List (Fin N × Fin N × Fin N)) (i j k : Fin N) :
    condB TL i j k = true ↔
      (i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ σ ∈ TL.map tri, ({i, j, k} : Finset (Fin N)) ⊆ σ) := by
  simp only [condB, mem3, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq, List.mem_map, tri, exists_exists_and_eq_and, Finset.insert_subset_iff,
    Finset.mem_insert, Finset.mem_singleton, Finset.singleton_subset_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, x, hx, ⟨h4, h5⟩, h6⟩
    exact ⟨h1, h2, h3, x, hx, by tauto, by tauto, by tauto⟩
  · rintro ⟨h1, h2, h3, x, hx, h4, h5, h6⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, x, hx, ⟨by tauto, by tauto⟩, by tauto⟩

lemma sgn3_eq_sgnB {N : ℕ} (TL : List (Fin N × Fin N × Fin N)) (pz : Fin N → ℤ × ℤ) (i j k : Fin N) :
    sgn3 (TL.map tri) pz i j k = sgnB TL pz i j k := by
  unfold sgn3 sgnB
  by_cases h : condB TL i j k = true
  · rw [if_pos h, if_pos ((condB_iff TL i j k).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((condB_iff TL i j k).2 h'))]

theorem sgnOK_of_bool {N : ℕ} (TL : List (Fin N × Fin N × Fin N)) (pz : Fin N → ℤ × ℤ)
    (h : sgnOKB TL pz = true) : SgnOK (TL.map tri) pz := by
  intro j k i
  simp only [sgnOKB, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h j k i
  rw [sgn3_eq_sgnB]
  refine ⟨fun hc => ?_, fun hne b hb hb' => ?_⟩
  · rcases h1 with h1 | h1
    · rw [(condB_iff TL i j k).2 hc] at h1; exact absurd h1 (by decide)
    · exact h1
  · rw [sgn3_eq_sgnB] at hb' ⊢
    rcases h2 with h2 | h2
    · exact absurd h2 hne
    · rcases h2 b with (h3 | h3) | h3
      · exact absurd h3 hb
      · exact absurd h3 hb'
      · exact h3

end Cap

end

noncomputable section
namespace Cap

def posP : Fin 9 → ℤ × ℤ := ![(12,0),(0,12),(-12,-12),(-1,0),(-2,1),(-3,-1),(3,0),(2,1),(1,-1)]
lemma posP_0 : posP 0 = (12, 0) := rfl
lemma posP_1 : posP 1 = (0, 12) := rfl
lemma posP_2 : posP 2 = (-12, -12) := rfl
lemma posP_3 : posP 3 = (-1, 0) := rfl
lemma posP_4 : posP 4 = (-2, 1) := rfl
lemma posP_5 : posP 5 = (-3, -1) := rfl
lemma posP_6 : posP 6 = (3, 0) := rfl
lemma posP_7 : posP 7 = (2, 1) := rfl
lemma posP_8 : posP 8 = (1, -1) := rfl
def TP : List (Fin 9 × Fin 9 × Fin 9) := [(0,1,7),(0,8,2),(0,7,6),(0,6,8),(1,2,5),(1,4,3),(1,3,7),(1,5,4),(2,3,5),(2,8,3),(3,8,7)]
def TA : List (Fin 9 × Fin 9 × Fin 9) := (6,7,8) :: TP
def certsA : List (ℤ × ℤ × ℤ) := [(0,0,0),(1,1,3),(1,-2,3),(-2,1,-3),(-1,-10,-12),(-11,-2,-24),(-1,11,-12),(-11,13,-24),(-1,-1,-3),(1,10,12),(0,-9,0),(11,-9,-24),(12,-1,-12),(1,-3,-1),(2,-1,-5),(-1,2,-3),(0,9,0),(1,-11,12),(12,-11,-12),(11,-13,24),(13,-3,-36),(-11,2,24),(-1,-1,1),(1,2,-1),(11,2,24),(-12,1,12),(11,-2,-24),(-13,3,36),(-1,2,1),(-12,11,12),(-11,9,24),(2,-1,3),(-1,3,1),(-1,-2,1)]
theorem tilingA : TilingOK posP certsA TA := tilingOK_of_bool _ _ _ (by decide)
lemma inTriP_0 (u v : ℝ) (h1 : 0 ≤ (-12:ℝ)*u+(-12)*v+(144)) (h2 : 0 ≤ (11:ℝ)*u+(2)*v+(-24)) (h3 : 0 ≤ (1:ℝ)*u+(10)*v+(-12)) : ∃ t ∈ TP, InTri posP t u v :=
  ⟨(0,1,7), by decide, by
    norm_num [InTri, edgeFn, posP_0, posP_1, posP_2, posP_3, posP_4, posP_5, posP_6, posP_7, posP_8]
    exact ⟨by linarith, by linarith, by linarith⟩⟩
lemma inTriP_1 (u v : ℝ) (h1 : 0 ≤ (1:ℝ)*u+(-11)*v+(-12)) (h2 : 0 ≤ (11:ℝ)*u+(-13)*v+(-24)) (h3 : 0 ≤ (-12:ℝ)*u+(24)*v+(144)) : ∃ t ∈ TP, InTri posP t u v :=
  ⟨(0,8,2), by decide, by
    norm_num [InTri, edgeFn, posP_0, posP_1, posP_2, posP_3, posP_4, posP_5, posP_6, posP_7, posP_8]
    exact ⟨by linarith, by linarith, by linarith⟩⟩
lemma inTriP_2 (u v : ℝ) (h1 : 0 ≤ (-1:ℝ)*u+(-10)*v+(12)) (h2 : 0 ≤ (1:ℝ)*u+(1)*v+(-3)) (h3 : 0 ≤ (0:ℝ)*u+(9)*v+(0)) : ∃ t ∈ TP, InTri posP t u v :=
  ⟨(0,7,6), by decide, by
    norm_num [InTri, edgeFn, posP_0, posP_1, posP_2, posP_3, posP_4, posP_5, posP_6, posP_7, posP_8]
    exact ⟨by linarith, by linarith, by linarith⟩⟩
lemma inTriP_3 (u v : ℝ) (h1 : 0 ≤ (0:ℝ)*u+(-9)*v+(0)) (h2 : 0 ≤ (1:ℝ)*u+(-2)*v+(-3)) (h3 : 0 ≤ (-1:ℝ)*u+(11)*v+(12)) : ∃ t ∈ TP, InTri posP t u v :=
  ⟨(0,6,8), by decide, by
    norm_num [InTri, edgeFn, posP_0, posP_1, posP_2, posP_3, posP_4, posP_5, posP_6, posP_7, posP_8]
    exact ⟨by linarith, by linarith, by linarith⟩⟩
lemma inTriP_4 (u v : ℝ) (h1 : 0 ≤ (24:ℝ)*u+(-12)*v+(144)) (h2 : 0 ≤ (-11:ℝ)*u+(9)*v+(-24)) (h3 : 0 ≤ (-13:ℝ)*u+(3)*v+(-36)) : ∃ t ∈ TP, InTri posP t u v :=
  ⟨(1,2,5), by decide, by
    norm_num [InTri, edgeFn, posP_0, posP_1, posP_2, posP_3, posP_4, posP_5, posP_6, posP_7, posP_8]
    exact ⟨by linarith, by linarith, by linarith⟩⟩
lemma inTriP_5 (u v : ℝ) (h1 : 0 ≤ (11:ℝ)*u+(-2)*v+(24)) (h2 : 0 ≤ (1:ℝ)*u+(1)*v+(1)) (h3 : 0 ≤ (-12:ℝ)*u+(1)*v+(-12)) : ∃ t ∈ TP, InTri posP t u v :=
  ⟨(1,4,3), by decide, by
    norm_num [InTri, edgeFn, posP_0, posP_1, posP_2, posP_3, posP_4, posP_5, posP_6, posP_7, posP_8]
    exact ⟨by linarith, by linarith, by linarith⟩⟩
lemma inTriP_6 (u v : ℝ) (h1 : 0 ≤ (12:ℝ)*u+(-1)*v+(12)) (h2 : 0 ≤ (-1:ℝ)*u+(3)*v+(-1)) (h3 : 0 ≤ (-11:ℝ)*u+(-2)*v+(24)) : ∃ t ∈ TP, InTri posP t u v :=
  ⟨(1,3,7), by decide, by
    norm_num [InTri, edgeFn, posP_0, posP_1, posP_2, posP_3, posP_4, posP_5, posP_6, posP_7, posP_8]
    exact ⟨by linarith, by linarith, by linarith⟩⟩
lemma inTriP_7 (u v : ℝ) (h1 : 0 ≤ (13:ℝ)*u+(-3)*v+(36)) (h2 : 0 ≤ (-2:ℝ)*u+(1)*v+(-5)) (h3 : 0 ≤ (-11:ℝ)*u+(2)*v+(-24)) : ∃ t ∈ TP, InTri posP t u v :=
  ⟨(1,5,4), by decide, by
    norm_num [InTri, edgeFn, posP_0, posP_1, posP_2, posP_3, posP_4, posP_5, posP_6, posP_7, posP_8]
    exact ⟨by linarith, by linarith, by linarith⟩⟩
lemma inTriP_8 (u v : ℝ) (h1 : 0 ≤ (-12:ℝ)*u+(11)*v+(-12)) (h2 : 0 ≤ (1:ℝ)*u+(-2)*v+(1)) (h3 : 0 ≤ (11:ℝ)*u+(-9)*v+(24)) : ∃ t ∈ TP, InTri posP t u v :=
  ⟨(2,3,5), by decide, by
    norm_num [InTri, edgeFn, posP_0, posP_1, posP_2, posP_3, posP_4, posP_5, posP_6, posP_7, posP_8]
    exact ⟨by linarith, by linarith, by linarith⟩⟩
lemma inTriP_9 (u v : ℝ) (h1 : 0 ≤ (-11:ℝ)*u+(13)*v+(24)) (h2 : 0 ≤ (-1:ℝ)*u+(-2)*v+(-1)) (h3 : 0 ≤ (12:ℝ)*u+(-11)*v+(12)) : ∃ t ∈ TP, InTri posP t u v :=
  ⟨(2,8,3), by decide, by
    norm_num [InTri, edgeFn, posP_0, posP_1, posP_2, posP_3, posP_4, posP_5, posP_6, posP_7, posP_8]
    exact ⟨by linarith, by linarith, by linarith⟩⟩
lemma inTriP_10 (u v : ℝ) (h1 : 0 ≤ (1:ℝ)*u+(2)*v+(1)) (h2 : 0 ≤ (-2:ℝ)*u+(1)*v+(3)) (h3 : 0 ≤ (1:ℝ)*u+(-3)*v+(1)) : ∃ t ∈ TP, InTri posP t u v :=
  ⟨(3,8,7), by decide, by
    norm_num [InTri, edgeFn, posP_0, posP_1, posP_2, posP_3, posP_4, posP_5, posP_6, posP_7, posP_8]
    exact ⟨by linarith, by linarith, by linarith⟩⟩
theorem coverP (u v : ℝ) (h1 : u + v ≤ 12) (h2 : v - 2 * u ≤ 12) (h3 : u - 2 * v ≤ 12)
    (hA : 1 ≤ (u + 2) + v ∨ 1 ≤ v - 2 * (u + 2) ∨ 1 ≤ (u + 2) - 2 * v)
    (hB : 1 ≤ (u - 2) + v ∨ 1 ≤ v - 2 * (u - 2) ∨ 1 ≤ (u - 2) - 2 * v) :
    ∃ t ∈ TP, InTri posP t u v := by
  rcases le_total 0 ((0:ℝ)*u+(1)*v+(0)) with h2 | h2
  ·
    rcases le_total 0 ((11:ℝ)*u+(-9)*v+(24)) with h4 | h4
    ·
      rcases le_total 0 ((1:ℝ)*u+(-2)*v+(1)) with h6 | h6
      ·
        rcases le_total 0 ((1:ℝ)*u+(-2)*v+(-3)) with h8 | h8
        ·
          rcases le_total 0 ((1:ℝ)*u+(10)*v+(-12)) with h10 | h10
          ·
            exact inTriP_0 u v (by linarith) (by linarith) (by linarith)
          ·
            exact inTriP_2 u v (by linarith) (by linarith) (by linarith)
        ·
          rcases le_total 0 ((1:ℝ)*u+(-3)*v+(1)) with h10 | h10
          ·
            rcases le_total 0 ((1:ℝ)*u+(10)*v+(-12)) with h12 | h12
            ·
              exact inTriP_0 u v (by linarith) (by linarith) (by linarith)
            ·
              rcases le_total 0 ((11:ℝ)*u+(2)*v+(-24)) with h14 | h14
              ·
                rcases le_total 0 ((11:ℝ)*u+(-13)*v+(-24)) with h16 | h16
                ·
                  rcases le_total 0 ((1:ℝ)*u+(1)*v+(-3)) with h18 | h18
                  ·
                    exact inTriP_2 u v (by linarith) (by linarith) (by linarith)
                  ·
                    rcases hB with h | h | h
                    · exact inTriP_2 u v (by linarith) (by linarith) (by linarith)
                    · exact inTriP_10 u v (by linarith) (by linarith) (by linarith)
                    · exact inTriP_3 u v (by linarith) (by linarith) (by linarith)
                ·
                  rcases le_total 0 ((1:ℝ)*u+(1)*v+(-3)) with h18 | h18
                  ·
                    exact inTriP_2 u v (by linarith) (by linarith) (by linarith)
                  ·
                    rcases hB with h | h | h
                    · exact inTriP_2 u v (by linarith) (by linarith) (by linarith)
                    · exact inTriP_10 u v (by linarith) (by linarith) (by linarith)
                    · exact inTriP_3 u v (by linarith) (by linarith) (by linarith)
              ·
                rcases le_total 0 ((2:ℝ)*u+(-1)*v+(-3)) with h16 | h16
                ·
                  rcases hB with h | h | h
                  · exact inTriP_2 u v (by linarith) (by linarith) (by linarith)
                  · exact inTriP_10 u v (by linarith) (by linarith) (by linarith)
                  · exact inTriP_3 u v (by linarith) (by linarith) (by linarith)
                ·
                  exact inTriP_10 u v (by linarith) (by linarith) (by linarith)
          ·
            rcases le_total 0 ((11:ℝ)*u+(-13)*v+(-24)) with h12 | h12
            ·
              exact inTriP_0 u v (by linarith) (by linarith) (by linarith)
            ·
              rcases le_total 0 ((2:ℝ)*u+(-1)*v+(-3)) with h14 | h14
              ·
                exact inTriP_0 u v (by linarith) (by linarith) (by linarith)
              ·
                rcases le_total 0 ((1:ℝ)*u+(10)*v+(-12)) with h16 | h16
                ·
                  rcases le_total 0 ((1:ℝ)*u+(1)*v+(-3)) with h18 | h18
                  ·
                    rcases le_total 0 ((11:ℝ)*u+(2)*v+(-24)) with h20 | h20
                    ·
                      exact inTriP_0 u v (by linarith) (by linarith) (by linarith)
                    ·
                      exact inTriP_6 u v (by linarith) (by linarith) (by linarith)
                  ·
                    exact inTriP_6 u v (by linarith) (by linarith) (by linarith)
                ·
                  exact inTriP_6 u v (by linarith) (by linarith) (by linarith)
      ·
        rcases le_total 0 ((12:ℝ)*u+(-11)*v+(12)) with h8 | h8
        ·
          rcases le_total 0 ((2:ℝ)*u+(-1)*v+(-3)) with h10 | h10
          ·
            exact inTriP_0 u v (by linarith) (by linarith) (by linarith)
          ·
            rcases le_total 0 ((11:ℝ)*u+(2)*v+(-24)) with h12 | h12
            ·
              exact inTriP_0 u v (by linarith) (by linarith) (by linarith)
            ·
              exact inTriP_6 u v (by linarith) (by linarith) (by linarith)
        ·
          rcases le_total 0 ((11:ℝ)*u+(2)*v+(-24)) with h10 | h10
          ·
            exact inTriP_0 u v (by linarith) (by linarith) (by linarith)
          ·
            rcases le_total 0 ((1:ℝ)*u+(1)*v+(-3)) with h12 | h12
            ·
              exact inTriP_6 u v (by linarith) (by linarith) (by linarith)
            ·
              rcases le_total 0 ((1:ℝ)*u+(10)*v+(-12)) with h14 | h14
              ·
                rcases le_total 0 ((12:ℝ)*u+(-1)*v+(12)) with h16 | h16
                ·
                  exact inTriP_6 u v (by linarith) (by linarith) (by linarith)
                ·
                  exact inTriP_5 u v (by linarith) (by linarith) (by linarith)
              ·
                rcases le_total 0 ((12:ℝ)*u+(-1)*v+(12)) with h16 | h16
                ·
                  exact inTriP_6 u v (by linarith) (by linarith) (by linarith)
                ·
                  rcases le_total 0 ((1:ℝ)*u+(1)*v+(1)) with h18 | h18
                  ·
                    exact inTriP_5 u v (by linarith) (by linarith) (by linarith)
                  ·
                    rcases hA with h | h | h
                    · exact inTriP_5 u v (by linarith) (by linarith) (by linarith)
                    · exact inTriP_7 u v (by linarith) (by linarith) (by linarith)
                    · exact inTriP_8 u v (by linarith) (by linarith) (by linarith)
    ·
      rcases le_total 0 ((12:ℝ)*u+(-1)*v+(12)) with h6 | h6
      ·
        rcases le_total 0 ((2:ℝ)*u+(-1)*v+(5)) with h8 | h8
        ·
          rcases le_total 0 ((11:ℝ)*u+(2)*v+(-24)) with h10 | h10
          ·
            exact inTriP_0 u v (by linarith) (by linarith) (by linarith)
          ·
            exact inTriP_6 u v (by linarith) (by linarith) (by linarith)
        ·
          rcases le_total 0 ((11:ℝ)*u+(2)*v+(-24)) with h10 | h10
          ·
            exact inTriP_0 u v (by linarith) (by linarith) (by linarith)
          ·
            exact inTriP_6 u v (by linarith) (by linarith) (by linarith)
      ·
        rcases le_total 0 ((1:ℝ)*u+(1)*v+(-3)) with h8 | h8
        ·
          rcases le_total 0 ((13:ℝ)*u+(-3)*v+(36)) with h10 | h10
          ·
            rcases le_total 0 ((11:ℝ)*u+(-2)*v+(24)) with h12 | h12
            ·
              exact inTriP_5 u v (by linarith) (by linarith) (by linarith)
            ·
              exact inTriP_7 u v (by linarith) (by linarith) (by linarith)
          ·
            exact inTriP_4 u v (by linarith) (by linarith) (by linarith)
        ·
          rcases le_total 0 ((1:ℝ)*u+(1)*v+(1)) with h10 | h10
          ·
            rcases le_total 0 ((13:ℝ)*u+(-3)*v+(36)) with h12 | h12
            ·
              rcases le_total 0 ((11:ℝ)*u+(-2)*v+(24)) with h14 | h14
              ·
                exact inTriP_5 u v (by linarith) (by linarith) (by linarith)
              ·
                exact inTriP_7 u v (by linarith) (by linarith) (by linarith)
            ·
              exact inTriP_4 u v (by linarith) (by linarith) (by linarith)
          ·
            rcases le_total 0 ((1:ℝ)*u+(2)*v+(1)) with h12 | h12
            ·
              rcases le_total 0 ((1:ℝ)*u+(10)*v+(-12)) with h14 | h14
              ·
                exact inTriP_4 u v (by linarith) (by linarith) (by linarith)
              ·
                rcases le_total 0 ((13:ℝ)*u+(-3)*v+(36)) with h16 | h16
                ·
                  rcases le_total 0 ((2:ℝ)*u+(-1)*v+(5)) with h18 | h18
                  ·
                    rcases hA with h | h | h
                    · exact inTriP_5 u v (by linarith) (by linarith) (by linarith)
                    · exact inTriP_7 u v (by linarith) (by linarith) (by linarith)
                    · exact inTriP_8 u v (by linarith) (by linarith) (by linarith)
                  ·
                    exact inTriP_7 u v (by linarith) (by linarith) (by linarith)
                ·
                  exact inTriP_4 u v (by linarith) (by linarith) (by linarith)
            ·
              rcases le_total 0 ((13:ℝ)*u+(-3)*v+(36)) with h14 | h14
              ·
                rcases le_total 0 ((2:ℝ)*u+(-1)*v+(5)) with h16 | h16
                ·
                  rcases hA with h | h | h
                  · exact inTriP_5 u v (by linarith) (by linarith) (by linarith)
                  · exact inTriP_7 u v (by linarith) (by linarith) (by linarith)
                  · exact inTriP_8 u v (by linarith) (by linarith) (by linarith)
                ·
                  exact inTriP_7 u v (by linarith) (by linarith) (by linarith)
              ·
                exact inTriP_4 u v (by linarith) (by linarith) (by linarith)
  ·
    rcases le_total 0 ((11:ℝ)*u+(-2)*v+(24)) with h4 | h4
    ·
      rcases le_total 0 ((1:ℝ)*u+(1)*v+(1)) with h6 | h6
      ·
        rcases le_total 0 ((1:ℝ)*u+(1)*v+(-3)) with h8 | h8
        ·
          rcases le_total 0 ((1:ℝ)*u+(-11)*v+(-12)) with h10 | h10
          ·
            exact inTriP_1 u v (by linarith) (by linarith) (by linarith)
          ·
            exact inTriP_3 u v (by linarith) (by linarith) (by linarith)
        ·
          rcases le_total 0 ((1:ℝ)*u+(2)*v+(1)) with h10 | h10
          ·
            rcases le_total 0 ((1:ℝ)*u+(-11)*v+(-12)) with h12 | h12
            ·
              exact inTriP_1 u v (by linarith) (by linarith) (by linarith)
            ·
              rcases le_total 0 ((11:ℝ)*u+(-13)*v+(-24)) with h14 | h14
              ·
                rcases le_total 0 ((11:ℝ)*u+(2)*v+(-24)) with h16 | h16
                ·
                  rcases le_total 0 ((1:ℝ)*u+(-2)*v+(-3)) with h18 | h18
                  ·
                    exact inTriP_3 u v (by linarith) (by linarith) (by linarith)
                  ·
                    rcases hB with h | h | h
                    · exact inTriP_2 u v (by linarith) (by linarith) (by linarith)
                    · exact inTriP_10 u v (by linarith) (by linarith) (by linarith)
                    · exact inTriP_3 u v (by linarith) (by linarith) (by linarith)
                ·
                  rcases le_total 0 ((1:ℝ)*u+(-2)*v+(-3)) with h18 | h18
                  ·
                    exact inTriP_3 u v (by linarith) (by linarith) (by linarith)
                  ·
                    rcases hB with h | h | h
                    · exact inTriP_2 u v (by linarith) (by linarith) (by linarith)
                    · exact inTriP_10 u v (by linarith) (by linarith) (by linarith)
                    · exact inTriP_3 u v (by linarith) (by linarith) (by linarith)
              ·
                rcases le_total 0 ((2:ℝ)*u+(-1)*v+(-3)) with h16 | h16
                ·
                  rcases hB with h | h | h
                  · exact inTriP_2 u v (by linarith) (by linarith) (by linarith)
                  · exact inTriP_10 u v (by linarith) (by linarith) (by linarith)
                  · exact inTriP_3 u v (by linarith) (by linarith) (by linarith)
                ·
                  exact inTriP_10 u v (by linarith) (by linarith) (by linarith)
          ·
            rcases le_total 0 ((11:ℝ)*u+(2)*v+(-24)) with h12 | h12
            ·
              exact inTriP_1 u v (by linarith) (by linarith) (by linarith)
            ·
              rcases le_total 0 ((2:ℝ)*u+(-1)*v+(-3)) with h14 | h14
              ·
                exact inTriP_1 u v (by linarith) (by linarith) (by linarith)
              ·
                rcases le_total 0 ((1:ℝ)*u+(-11)*v+(-12)) with h16 | h16
                ·
                  rcases le_total 0 ((1:ℝ)*u+(-2)*v+(-3)) with h18 | h18
                  ·
                    rcases le_total 0 ((11:ℝ)*u+(-13)*v+(-24)) with h20 | h20
                    ·
                      exact inTriP_1 u v (by linarith) (by linarith) (by linarith)
                    ·
                      exact inTriP_9 u v (by linarith) (by linarith) (by linarith)
                  ·
                    exact inTriP_9 u v (by linarith) (by linarith) (by linarith)
                ·
                  exact inTriP_9 u v (by linarith) (by linarith) (by linarith)
      ·
        rcases le_total 0 ((12:ℝ)*u+(-1)*v+(12)) with h8 | h8
        ·
          rcases le_total 0 ((2:ℝ)*u+(-1)*v+(-3)) with h10 | h10
          ·
            exact inTriP_1 u v (by linarith) (by linarith) (by linarith)
          ·
            rcases le_total 0 ((11:ℝ)*u+(-13)*v+(-24)) with h12 | h12
            ·
              exact inTriP_1 u v (by linarith) (by linarith) (by linarith)
            ·
              exact inTriP_9 u v (by linarith) (by linarith) (by linarith)
        ·
          rcases le_total 0 ((11:ℝ)*u+(-13)*v+(-24)) with h10 | h10
          ·
            exact inTriP_1 u v (by linarith) (by linarith) (by linarith)
          ·
            rcases le_total 0 ((1:ℝ)*u+(-2)*v+(-3)) with h12 | h12
            ·
              exact inTriP_9 u v (by linarith) (by linarith) (by linarith)
            ·
              rcases le_total 0 ((1:ℝ)*u+(-11)*v+(-12)) with h14 | h14
              ·
                rcases le_total 0 ((12:ℝ)*u+(-11)*v+(12)) with h16 | h16
                ·
                  exact inTriP_9 u v (by linarith) (by linarith) (by linarith)
                ·
                  exact inTriP_8 u v (by linarith) (by linarith) (by linarith)
              ·
                rcases le_total 0 ((12:ℝ)*u+(-11)*v+(12)) with h16 | h16
                ·
                  exact inTriP_9 u v (by linarith) (by linarith) (by linarith)
                ·
                  rcases le_total 0 ((1:ℝ)*u+(-2)*v+(1)) with h18 | h18
                  ·
                    exact inTriP_8 u v (by linarith) (by linarith) (by linarith)
                  ·
                    rcases hA with h | h | h
                    · exact inTriP_5 u v (by linarith) (by linarith) (by linarith)
                    · exact inTriP_7 u v (by linarith) (by linarith) (by linarith)
                    · exact inTriP_8 u v (by linarith) (by linarith) (by linarith)
    ·
      rcases le_total 0 ((12:ℝ)*u+(-11)*v+(12)) with h6 | h6
      ·
        rcases le_total 0 ((2:ℝ)*u+(-1)*v+(5)) with h8 | h8
        ·
          rcases le_total 0 ((13:ℝ)*u+(-3)*v+(36)) with h10 | h10
          ·
            rcases le_total 0 ((11:ℝ)*u+(-13)*v+(-24)) with h12 | h12
            ·
              exact inTriP_1 u v (by linarith) (by linarith) (by linarith)
            ·
              exact inTriP_9 u v (by linarith) (by linarith) (by linarith)
          ·
            rcases le_total 0 ((11:ℝ)*u+(-13)*v+(-24)) with h12 | h12
            ·
              exact inTriP_1 u v (by linarith) (by linarith) (by linarith)
            ·
              exact inTriP_9 u v (by linarith) (by linarith) (by linarith)
        ·
          rcases le_total 0 ((11:ℝ)*u+(-13)*v+(-24)) with h10 | h10
          ·
            exact inTriP_1 u v (by linarith) (by linarith) (by linarith)
          ·
            exact inTriP_9 u v (by linarith) (by linarith) (by linarith)
      ·
        rcases le_total 0 ((1:ℝ)*u+(-2)*v+(-3)) with h8 | h8
        ·
          rcases le_total 0 ((11:ℝ)*u+(-9)*v+(24)) with h10 | h10
          ·
            exact inTriP_8 u v (by linarith) (by linarith) (by linarith)
          ·
            exact inTriP_4 u v (by linarith) (by linarith) (by linarith)
        ·
          rcases le_total 0 ((1:ℝ)*u+(-2)*v+(1)) with h10 | h10
          ·
            rcases le_total 0 ((11:ℝ)*u+(-9)*v+(24)) with h12 | h12
            ·
              exact inTriP_8 u v (by linarith) (by linarith) (by linarith)
            ·
              exact inTriP_4 u v (by linarith) (by linarith) (by linarith)
          ·
            rcases le_total 0 ((1:ℝ)*u+(-3)*v+(1)) with h12 | h12
            ·
              rcases le_total 0 ((1:ℝ)*u+(-11)*v+(-12)) with h14 | h14
              ·
                exact inTriP_4 u v (by linarith) (by linarith) (by linarith)
              ·
                rcases le_total 0 ((13:ℝ)*u+(-3)*v+(36)) with h16 | h16
                ·
                  rcases le_total 0 ((11:ℝ)*u+(-9)*v+(24)) with h18 | h18
                  ·
                    rcases hA with h | h | h
                    · exact inTriP_5 u v (by linarith) (by linarith) (by linarith)
                    · exact inTriP_7 u v (by linarith) (by linarith) (by linarith)
                    · exact inTriP_8 u v (by linarith) (by linarith) (by linarith)
                  ·
                    rcases le_total 0 ((2:ℝ)*u+(-1)*v+(5)) with h20 | h20
                    ·
                      rcases hA with h | h | h
                      · exact inTriP_5 u v (by linarith) (by linarith) (by linarith)
                      · exact inTriP_7 u v (by linarith) (by linarith) (by linarith)
                      · exact inTriP_8 u v (by linarith) (by linarith) (by linarith)
                    ·
                      exact inTriP_7 u v (by linarith) (by linarith) (by linarith)
                ·
                  exact inTriP_4 u v (by linarith) (by linarith) (by linarith)
            ·
              rcases le_total 0 ((13:ℝ)*u+(-3)*v+(36)) with h14 | h14
              ·
                rcases le_total 0 ((2:ℝ)*u+(-1)*v+(5)) with h16 | h16
                ·
                  rcases hA with h | h | h
                  · exact inTriP_5 u v (by linarith) (by linarith) (by linarith)
                  · exact inTriP_7 u v (by linarith) (by linarith) (by linarith)
                  · exact inTriP_8 u v (by linarith) (by linarith) (by linarith)
                ·
                  exact inTriP_7 u v (by linarith) (by linarith) (by linarith)
              ·
                exact inTriP_4 u v (by linarith) (by linarith) (by linarith)

end Cap

end

noncomputable section
open Set Topology

namespace Cap

/-- radial gauge data -/
structure Gauge (G : ℂ → ℝ) : Prop where
  cont : Continuous G
  zero : G 0 = 0
  lower : ∃ c : ℝ, 0 < c ∧ ∀ w, c * ‖w‖ ≤ G w
  mono : ∀ w : ℂ, w ≠ 0 → ∀ s t : ℝ, 0 ≤ s → s < t → G (s • w) < G (t • w)

def rad (G : ℂ → ℝ) (w : ℂ) : ℂ := (G w / ‖w‖) • w

lemma rad_zero (G : ℂ → ℝ) : rad G 0 = 0 := by simp [rad]

lemma rad_eq_self {G : ℂ → ℝ} {w : ℂ} (h : G w = ‖w‖) : rad G w = w := by
  by_cases hw : w = 0
  · subst hw; exact rad_zero G
  · rw [rad, h, div_self (norm_ne_zero_iff.2 hw), one_smul]

namespace Gauge
variable {G : ℂ → ℝ} (hG : Gauge G)
include hG

lemma nonneg (w : ℂ) : 0 ≤ G w := by
  obtain ⟨c, hc, h⟩ := hG.lower
  exact le_trans (by positivity) (h w)

lemma pos {w : ℂ} (hw : w ≠ 0) : 0 < G w := by
  obtain ⟨c, hc, h⟩ := hG.lower
  exact lt_of_lt_of_le (mul_pos hc (norm_pos_iff.2 hw)) (h w)

lemma norm_rad (w : ℂ) : ‖rad G w‖ = G w := by
  by_cases hw : w = 0
  · subst hw; simp [rad, hG.zero]
  · rw [rad, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hG.nonneg w) (norm_nonneg w)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]

lemma rad_ne_zero {w : ℂ} (hw : w ≠ 0) : rad G w ≠ 0 := by
  rw [← norm_ne_zero_iff, hG.norm_rad]; exact (hG.pos hw).ne'

lemma continuous_rad : Continuous (rad G) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [ContinuousAt, rad_zero G, tendsto_zero_iff_norm_tendsto_zero]
    have : (fun w => ‖rad G w‖) = G := funext hG.norm_rad
    rw [this]
    have := hG.cont.tendsto 0
    rwa [hG.zero] at this
  · have h1 : ContinuousAt (fun w : ℂ => G w / ‖w‖) w :=
      hG.cont.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hw)
    exact h1.smul continuousAt_id

lemma injective_rad : Function.Injective (rad G) := by
  intro w w' h
  by_cases hw : w = 0
  · subst hw
    rw [rad_zero G] at h
    by_contra hw'
    exact hG.rad_ne_zero (Ne.symm hw') h.symm
  · have hw' : w' ≠ 0 := by
      rintro rfl
      rw [rad_zero G] at h
      exact hG.rad_ne_zero hw h
    have hn : G w = G w' := by rw [← hG.norm_rad w, ← hG.norm_rad w', h]
    have ha : 0 < G w / ‖w‖ := div_pos (hG.pos hw) (norm_pos_iff.2 hw)
    have ha' : 0 < G w' / ‖w'‖ := div_pos (hG.pos hw') (norm_pos_iff.2 hw')
    set t : ℝ := (G w / ‖w‖) / (G w' / ‖w'‖) with ht
    have htpos : 0 < t := div_pos ha ha'
    have hw't : w' = t • w := by
      have : (G w' / ‖w'‖) • w' = (G w / ‖w‖) • w := h.symm
      rw [ht, div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ ha'.ne', one_smul]
    rcases lt_trichotomy t 1 with h1 | h1 | h1
    · have := hG.mono w hw t 1 htpos.le h1
      rw [one_smul, ← hw't] at this
      linarith
    · rw [hw't, h1, one_smul]
    · have := hG.mono w hw 1 t zero_le_one h1
      rw [one_smul, ← hw't] at this
      linarith

lemma surjective_rad : Function.Surjective (rad G) := by
  intro v
  by_cases hv : v = 0
  · exact ⟨0, by rw [rad_zero G, hv]⟩
  · obtain ⟨c, hc, hlow⟩ := hG.lower
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hcont : ContinuousOn (fun t : ℝ => G (t • v)) (Set.Icc 0 (1 / c)) :=
      (hG.cont.comp (continuous_id.smul continuous_const)).continuousOn
    have h0 : (fun t : ℝ => G (t • v)) 0 ≤ ‖v‖ := by simp [hG.zero]
    have h1 : ‖v‖ ≤ (fun t : ℝ => G (t • v)) (1 / c) := by
      have := hlow ((1 / c) • v)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← mul_assoc,
        mul_one_div_cancel hc.ne', one_mul] at this
      exact this
    obtain ⟨t, ⟨ht0, -⟩, ht⟩ := intermediate_value_Icc (by positivity : (0:ℝ) ≤ 1 / c) hcont ⟨h0, h1⟩
    simp only at ht
    have htpos : 0 < t := by
      rcases ht0.lt_or_eq with h | h
      · exact h
      · rw [← h, zero_smul, hG.zero] at ht
        linarith
    refine ⟨t • v, ?_⟩
    rw [rad, ht, norm_smul, Real.norm_eq_abs, abs_of_pos htpos, smul_smul]
    have : ‖v‖ / (t * ‖v‖) * t = 1 := by field_simp
    rw [this, one_smul]

lemma rad_im_sign (w : ℂ) : ∃ a : ℝ, 0 ≤ a ∧ (w ≠ 0 → 0 < a) ∧ rad G w = a • w :=
  ⟨G w / ‖w‖, div_nonneg (hG.nonneg w) (norm_nonneg w),
    fun hw => div_pos (hG.pos hw) (norm_pos_iff.2 hw), rfl⟩

end Gauge

end Cap

end

noncomputable section
open Set Topology

namespace Cap

def s3 : ℝ := Real.sqrt 3
lemma s3_sq : s3 * s3 = 3 := Real.mul_self_sqrt (by norm_num)
lemma s3_pos : 0 < s3 := Real.sqrt_pos.2 (by norm_num)

def Ng (z : ℂ) : ℝ := max (-2 * z.re) (max (z.re + s3 * z.im) (z.re - s3 * z.im))

lemma Ng_cont : Continuous Ng := by unfold Ng; fun_prop

lemma Ng_smul (t : ℝ) (ht : 0 ≤ t) (z : ℂ) : Ng (t • z) = t * Ng z := by
  simp only [Ng, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  rw [mul_max_of_nonneg _ _ ht, mul_max_of_nonneg _ _ ht]
  congr 1
  · ring
  · congr 1 <;> ring

lemma norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma norm_le_Ng (z : ℂ) : ‖z‖ ≤ Ng z := by
  set M := Ng z with hM
  have h0 : -2 * z.re ≤ M := le_max_left _ _
  have h1 : z.re + s3 * z.im ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : z.re - s3 * z.im ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM0 : 0 ≤ M := by linarith
  have hsq : ‖z‖ ^ 2 ≤ M ^ 2 := by
    rw [norm_sq_eq]
    nlinarith [mul_nonneg (sub_nonneg.2 h0) (show 0 ≤ -2 * z.re + 2 * M by linarith),
      mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ z.re + s3 * z.im + 2 * M by linarith),
      mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ z.re - s3 * z.im + 2 * M by linarith), s3_sq]
  exact (abs_le_of_sq_le_sq' hsq hM0).2

lemma Ng_le (z : ℂ) : Ng z ≤ 2 * ‖z‖ := by
  have hn := norm_nonneg z
  have hz := norm_sq_eq z
  have key : ∀ p : ℝ, p ^ 2 ≤ (2 * ‖z‖) ^ 2 → p ≤ 2 * ‖z‖ := fun p hp =>
    (abs_le_of_sq_le_sq' hp (by positivity)).2
  refine max_le (key _ ?_) (max_le (key _ ?_) (key _ ?_))
  · nlinarith [sq_nonneg z.im]
  · nlinarith [sq_nonneg (s3 * z.re - z.im), s3_sq]
  · nlinarith [sq_nonneg (s3 * z.re + z.im), s3_sq]

lemma Ng_pos {w : ℂ} (hw : w ≠ 0) : 0 < Ng w :=
  lt_of_lt_of_le (norm_pos_iff.2 hw) (norm_le_Ng w)

lemma norm_smul_lt {w : ℂ} (hw : w ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ‖s • w‖ < ‖t • w‖ := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,
    abs_of_nonneg (hs.trans hst.le)]
  exact mul_lt_mul_of_pos_right hst (norm_pos_iff.2 hw)

lemma Ng_smul_lt {w : ℂ} (hw : w ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Ng (s • w) < Ng (t • w) := by
  rw [Ng_smul s hs, Ng_smul t (hs.trans hst.le)]
  exact mul_lt_mul_of_pos_right hst (Ng_pos hw)

/-- hole gauge -/
def G1 (r : ℝ) (w : ℂ) : ℝ := max ‖w‖ (min (Ng w) (3 / 4 * r + 1 / 4 * Ng w))

lemma gauge_G1 {r : ℝ} (hr : 0 < r) : Gauge (G1 r) where
  cont := by unfold G1; exact continuous_norm.max (Ng_cont.min (by have := Ng_cont; fun_prop))
  zero := by
    have : Ng 0 = 0 := by simp [Ng]
    simp only [G1, norm_zero, this]
    rw [min_eq_left (by linarith), max_self]
  lower := ⟨1, one_pos, fun w => by rw [one_mul]; exact le_max_left _ _⟩
  mono w hw s t hs hst := by
    have h1 := norm_smul_lt hw hs hst
    have h2 := Ng_smul_lt hw hs hst
    exact max_lt_max h1 (min_lt_min h2 (by linarith))

lemma G1_ge_iff {r : ℝ} (w : ℂ) : r ≤ G1 r w ↔ r ≤ Ng w := by
  have := norm_le_Ng w
  constructor
  · intro h
    rcases le_max_iff.1 h with h | h
    · linarith
    · exact (le_min_iff.1 h).1
  · intro h
    exact le_max_of_le_right (le_min h (by linarith))

lemma G1_eq {r : ℝ} {w : ℂ} (h : Ng w = r) : G1 r w = r := by
  have := norm_le_Ng w
  rw [G1, h, min_eq_left (by linarith), max_eq_right (by linarith)]

lemma G1_far {r : ℝ} {w : ℂ} (h : 3 / 2 * r ≤ ‖w‖) : G1 r w = ‖w‖ := by
  have := Ng_le w
  rw [G1]
  exact max_eq_left (le_trans (min_le_right _ _) (by linarith))

/-- outer gauge -/
def G2 (w : ℂ) : ℝ := min ‖w‖ (max (Ng w / 2) (1 / 2 + Ng w / 4))

lemma gauge_G2 : Gauge G2 where
  cont := by unfold G2; exact continuous_norm.min ((by have := Ng_cont; fun_prop : Continuous fun w => Ng w / 2).max (by have := Ng_cont; fun_prop))
  zero := by
    have : Ng 0 = 0 := by simp [Ng]
    simp only [G2, norm_zero, this]
    exact min_eq_left (le_max_of_le_right (by norm_num))
  lower := ⟨1 / 2, by norm_num, fun w => by
    have := Ng_le w; have := norm_le_Ng w
    exact le_min (by linarith [norm_nonneg w]) (le_max_of_le_left (by linarith))⟩
  mono w hw s t hs hst := by
    have h1 := norm_smul_lt hw hs hst
    have h2 := Ng_smul_lt hw hs hst
    exact min_lt_min h1 (max_lt_max (by linarith) (by linarith))

lemma G2_le_iff (w : ℂ) : G2 w ≤ 1 ↔ Ng w ≤ 2 := by
  have := Ng_le w
  constructor
  · intro h
    rcases min_le_iff.1 h with h | h
    · linarith
    · have := (max_le_iff.1 h).1; linarith
  · intro h
    exact min_le_of_right_le (max_le (by linarith) (by linarith))

lemma G2_eq {w : ℂ} (h : Ng w = 2) : G2 w = 1 := by
  have := Ng_le w
  rw [G2, h]
  norm_num
  linarith

lemma G2_near {w : ℂ} (h : ‖w‖ ≤ 2 / 3) : G2 w = ‖w‖ := by
  have := norm_le_Ng w
  rw [G2]
  exact min_eq_left (le_max_of_le_right (by linarith))

/-- rescaling gauge -/
def GS (w : ℂ) : ℝ := max ‖w‖ (min (3 / 2 * ‖w‖) (1 / 6 + 1 / 2 * ‖w‖))

lemma gauge_GS : Gauge GS where
  cont := by unfold GS; fun_prop
  zero := by simp [GS]
  lower := ⟨1, one_pos, fun w => by rw [one_mul]; exact le_max_left _ _⟩
  mono w hw s t hs hst := by
    have h1 := norm_smul_lt hw hs hst
    exact max_lt_max h1 (min_lt_min (by linarith) (by linarith))

lemma GS_ge_iff (w : ℂ) : 1 / 4 ≤ GS w ↔ 1 / 6 ≤ ‖w‖ := by
  constructor
  · intro h
    rcases le_max_iff.1 h with h | h
    · linarith
    · have := (le_min_iff.1 h).1; linarith
  · intro h
    exact le_max_of_le_right (le_min (by linarith) (by linarith))

lemma GS_eq {w : ℂ} (h : ‖w‖ = 1 / 6) : GS w = 1 / 4 := by
  rw [GS, h]; norm_num

lemma GS_far {w : ℂ} (h : 1 / 3 ≤ ‖w‖) : GS w = ‖w‖ := by
  rw [GS]
  exact max_eq_left (le_trans (min_le_right _ _) (by linarith))

lemma GS_le_iff (w : ℂ) : GS w ≤ 1 ↔ ‖w‖ ≤ 1 := by
  constructor
  · intro h; exact le_trans (le_max_left _ _) h
  · intro h
    exact max_le h (le_trans (min_le_right _ _) (by linarith))

end Cap

end

noncomputable section
open Set Topology

namespace Cap

def Fh (c : ℂ) (r : ℝ) (z : ℂ) : ℂ := c + rad (G1 r) (z - c)
def Fo (z : ℂ) : ℂ := rad G2 z
def FS (z : ℂ) : ℂ := rad GS z

section Fh
variable {c : ℂ} {r : ℝ} (hr : 0 < r)
include hr

lemma Fh_cont : Continuous (Fh c r) :=
  continuous_const.add ((gauge_G1 hr).continuous_rad.comp (continuous_id.sub continuous_const))

lemma Fh_inj : Function.Injective (Fh c r) := fun z z' h => by
  have := (gauge_G1 hr).injective_rad (add_left_cancel h)
  exact sub_left_injective this

lemma Fh_surj : Function.Surjective (Fh c r) := fun v => by
  obtain ⟨w, hw⟩ := (gauge_G1 hr).surjective_rad (v - c)
  exact ⟨w + c, by simp [Fh, hw]⟩

lemma Fh_norm (z : ℂ) : ‖Fh c r z - c‖ = G1 r (z - c) := by
  simp [Fh, (gauge_G1 hr).norm_rad]

omit hr in
lemma Fh_far {z : ℂ} (h : 3 / 2 * r ≤ ‖z - c‖) : Fh c r z = z := by
  rw [Fh, rad_eq_self (G1_far h)]; ring

lemma Fh_near {z : ℂ} (h : ‖z - c‖ < 3 / 2 * r) : ‖Fh c r z - c‖ < 3 / 2 * r := by
  rw [Fh_norm hr, G1]
  have := Ng_le (z - c)
  exact max_lt h (lt_of_le_of_lt (min_le_right _ _) (by linarith))

lemma Fh_pres (Q : ℂ → Prop) (hQ : ∀ z, ‖z - c‖ < 3 / 2 * r → Q z) (z : ℂ) :
    Q (Fh c r z) ↔ Q z := by
  by_cases h : ‖z - c‖ < 3 / 2 * r
  · exact ⟨fun _ => hQ z h, fun _ => hQ _ (Fh_near hr h)⟩
  · rw [Fh_far (not_lt.1 h)]

lemma Fh_ray (z : ℂ) : ∃ a : ℝ, 0 ≤ a ∧ (z ≠ c → 0 < a) ∧ Fh c r z = c + a • (z - c) := by
  obtain ⟨a, ha, hpos, h⟩ := (gauge_G1 hr).rad_im_sign (z - c)
  exact ⟨a, ha, fun hz => hpos (sub_ne_zero.2 hz), by rw [Fh, h]⟩

omit hr in
lemma Fh_bdry {z : ℂ} (h : Ng (z - c) = r) : Fh c r z = c + (r / ‖z - c‖) • (z - c) := by
  rw [Fh, rad, G1_eq h]

end Fh

lemma Fo_cont : Continuous Fo := gauge_G2.continuous_rad
lemma Fo_inj : Function.Injective Fo := gauge_G2.injective_rad
lemma Fo_surj : Function.Surjective Fo := gauge_G2.surjective_rad
lemma Fo_norm (z : ℂ) : ‖Fo z‖ = G2 z := gauge_G2.norm_rad z
lemma Fo_near {z : ℂ} (h : ‖z‖ ≤ 2 / 3) : Fo z = z := rad_eq_self (G2_near h)
lemma Fo_far {z : ℂ} (h : 2 / 3 < ‖z‖) : 2 / 3 < ‖Fo z‖ := by
  rw [Fo_norm, G2]
  have := norm_le_Ng z
  exact lt_min h (lt_max_of_lt_right (by linarith))
lemma Fo_pres (Q : ℂ → Prop) (hQ : ∀ z, 2 / 3 < ‖z‖ → Q z) (z : ℂ) : Q (Fo z) ↔ Q z := by
  by_cases h : 2 / 3 < ‖z‖
  · exact ⟨fun _ => hQ z h, fun _ => hQ _ (Fo_far h)⟩
  · rw [Fo_near (not_lt.1 h)]
lemma Fo_ray (z : ℂ) : ∃ a : ℝ, 0 ≤ a ∧ (z ≠ 0 → 0 < a) ∧ Fo z = a • z := gauge_G2.rad_im_sign z
lemma Fo_bdry {z : ℂ} (h : Ng z = 2) : Fo z = (1 / ‖z‖) • z := by rw [Fo, rad, G2_eq h]

lemma FS_cont : Continuous FS := gauge_GS.continuous_rad
lemma FS_inj : Function.Injective FS := gauge_GS.injective_rad
lemma FS_surj : Function.Surjective FS := gauge_GS.surjective_rad
lemma FS_norm (z : ℂ) : ‖FS z‖ = GS z := gauge_GS.norm_rad z
lemma FS_far {z : ℂ} (h : 1 / 3 ≤ ‖z‖) : FS z = z := rad_eq_self (GS_far h)
lemma FS_ray (z : ℂ) : ∃ a : ℝ, 0 ≤ a ∧ (z ≠ 0 → 0 < a) ∧ FS z = a • z := gauge_GS.rad_im_sign z
lemma FS_bdry {z : ℂ} (h : ‖z‖ = 1 / 6) : FS z = (3 / 2 : ℝ) • z := by
  rw [FS, rad, GS_eq h, h]; norm_num

/-- the slide -/
def phi (s : ℝ) : ℝ := 1 / 3 * min 1 (max 0 (2 * (1 - s)))
def Esl (z : ℂ) : ℂ := z + (phi ‖z‖ : ℝ)

lemma phi_cont : Continuous phi := by unfold phi; fun_prop
lemma phi_nonneg (s : ℝ) : 0 ≤ phi s := by unfold phi; positivity
lemma phi_le (s : ℝ) : phi s ≤ 1 / 3 := by
  unfold phi; linarith [min_le_left (1:ℝ) (max 0 (2 * (1 - s)))]
lemma phi_far {s : ℝ} (h : 1 ≤ s) : phi s = 0 := by
  unfold phi; rw [max_eq_left (by linarith), min_eq_right (by norm_num)]; ring
lemma phi_near {s : ℝ} (h : s ≤ 1 / 2) : phi s = 1 / 3 := by
  unfold phi; rw [min_eq_left (le_max_of_le_right (by linarith))]; ring
lemma phi_lip (s t : ℝ) : |phi s - phi t| ≤ 2 / 3 * |s - t| := by
  unfold phi
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 3)]
  have h1 : |min 1 (max 0 (2 * (1 - s))) - min 1 (max 0 (2 * (1 - t)))| ≤
      |max 0 (2 * (1 - s)) - max 0 (2 * (1 - t))| := abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
  have h2 : |max 0 (2 * (1 - s)) - max 0 (2 * (1 - t))| ≤ |2 * (1 - s) - 2 * (1 - t)| :=
    abs_max_sub_max_le_max _ _ _ _ |>.trans (by simp)
  have h3 : |2 * (1 - s) - 2 * (1 - t)| = 2 * |s - t| := by
    rw [show 2 * (1 - s) - 2 * (1 - t) = 2 * (t - s) by ring, abs_mul, abs_sub_comm]; norm_num
  linarith

lemma Esl_cont : Continuous Esl := by
  unfold Esl
  exact continuous_id.add (Complex.continuous_ofReal.comp (phi_cont.comp continuous_norm))

lemma Esl_im (z : ℂ) : (Esl z).im = z.im := by simp [Esl]
lemma Esl_re (z : ℂ) : (Esl z).re = z.re + phi ‖z‖ := by simp [Esl]

lemma Esl_far {z : ℂ} (h : 1 ≤ ‖z‖) : Esl z = z := by simp [Esl, phi_far h]
lemma Esl_near {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : Esl z = z + (1 / 3 : ℝ) := by rw [Esl, phi_near h]

lemma Esl_inj : Function.Injective Esl := by
  intro z z' h
  have h1 : z - z' = ((phi ‖z'‖ - phi ‖z‖ : ℝ) : ℂ) := by
    unfold Esl at h
    push_cast
    linear_combination h
  have h2 : ‖z - z'‖ ≤ 2 / 3 * ‖z - z'‖ := by
    calc ‖z - z'‖ = |phi ‖z'‖ - phi ‖z‖| := by rw [h1, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 / 3 * |‖z'‖ - ‖z‖| := phi_lip _ _
      _ ≤ 2 / 3 * ‖z - z'‖ := by
        have := abs_norm_sub_norm_le z' z
        rw [norm_sub_rev z' z] at this
        linarith
  have h3 : ‖z - z'‖ = 0 := by linarith [norm_nonneg (z - z')]
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

lemma Esl_surj : Function.Surjective Esl := by
  intro w
  have hcont : ContinuousOn (fun t : ℝ => t - phi ‖w - (t : ℂ)‖) (Set.Icc 0 (1 / 3)) := by
    apply Continuous.continuousOn
    exact continuous_id.sub (phi_cont.comp (continuous_norm.comp
      (continuous_const.sub Complex.continuous_ofReal)))
  have h0 : (fun t : ℝ => t - phi ‖w - (t : ℂ)‖) 0 ≤ 0 := by
    simp only [zero_sub]; linarith [phi_nonneg ‖w - ((0:ℝ) : ℂ)‖]
  have h1 : 0 ≤ (fun t : ℝ => t - phi ‖w - (t : ℂ)‖) (1 / 3) := by
    simp only; linarith [phi_le ‖w - ((1 / 3 : ℝ) : ℂ)‖]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1 / 3) hcont ⟨h0, h1⟩
  simp only at ht
  refine ⟨w - (t : ℂ), ?_⟩
  have : phi ‖w - (t : ℂ)‖ = t := by linarith
  rw [Esl, this]; ring

lemma Esl_le_one (z : ℂ) : ‖Esl z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
  constructor
  · intro h
    by_contra hz
    rw [Esl_far (not_le.1 hz).le] at h
    exact hz h
  · intro h
    by_contra hz
    have := Esl_far (not_le.1 hz).le
    rw [Esl_inj this] at hz
    exact hz h

lemma Esl_hole (z : ℂ) : 1 / 6 ≤ ‖Esl z‖ ↔ 1 / 6 ≤ ‖z - (-(1 / 3 : ℝ) : ℂ)‖ := by
  by_cases h : ‖z‖ ≤ 1 / 2
  · rw [Esl_near h]; simp [sub_neg_eq_add]
  · have h' : 1 / 2 < ‖z‖ := not_le.1 h
    have e1 : 1 / 6 ≤ ‖Esl z‖ := by
      have : ‖z‖ - ‖((phi ‖z‖ : ℝ) : ℂ)‖ ≤ ‖Esl z‖ := by
        rw [Esl]
        have := norm_sub_norm_le z (-((phi ‖z‖ : ℝ) : ℂ))
        simpa using this
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (phi_nonneg _)] at this
      linarith [phi_le ‖z‖]
    have e2 : 1 / 6 ≤ ‖z - (-(1 / 3 : ℝ) : ℂ)‖ := by
      have := norm_sub_norm_le z (-(1 / 3 : ℝ) : ℂ)
      have h3 : ‖(-(1 / 3 : ℝ) : ℂ)‖ = 1 / 3 := by
        rw [← Complex.ofReal_neg, Complex.norm_real]; norm_num
      rw [h3] at this
      linarith
    exact ⟨fun _ => e2, fun _ => e1⟩

end Cap

end

noncomputable section
open Set Topology ModularFunctor

namespace Cap

def c1 : ℂ := ((-(1 / 3) : ℝ) : ℂ)
def c2 : ℂ := ((1 / 3 : ℝ) : ℂ)

lemma mem_model1 (z : ℂ) : z ∈ modelSurface 1 ↔ ‖z‖ ≤ 1 := by
  simp only [modelSurface, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro _ j hj
  exact absurd (by omega) hj

lemma mem_model2 (z : ℂ) : z ∈ modelSurface 2 ↔ ‖z‖ ≤ 1 ∧ 1 / 4 ≤ ‖z‖ := by
  simp only [modelSurface, Set.mem_ofPred_eq, Fin.forall_fin_two, modelRadius, modelCentre]
  norm_num

lemma mem_model3 (z : ℂ) :
    z ∈ modelSurface 3 ↔ ‖z‖ ≤ 1 ∧ 1 / 6 ≤ ‖z - c1‖ ∧ 1 / 6 ≤ ‖z - c2‖ := by
  simp only [modelSurface, Set.mem_ofPred_eq, Fin.forall_fin_succ, modelRadius, modelCentre, c1, c2]
  norm_num

def cD (z : ℂ) : ℂ := Fo z
def cP (z : ℂ) : ℂ := Fo (Fh c1 (1 / 6) (Fh c2 (1 / 6) z))
def cA (z : ℂ) : ℂ := FS (Esl (Fo (Fh c1 (1 / 6) z)))

def OmD : Set ℂ := {z | Ng z ≤ 2}
def OmA : Set ℂ := {z | Ng z ≤ 2 ∧ 1 / 6 ≤ Ng (z - c1)}
def OmP : Set ℂ := {z | Ng z ≤ 2 ∧ 1 / 6 ≤ Ng (z - c1) ∧ 1 / 6 ≤ Ng (z - c2)}

lemma r6 : (0:ℝ) < 1 / 6 := by norm_num

lemma norm_c1 : ‖c1‖ = 1 / 3 := by rw [c1, Complex.norm_real]; norm_num
lemma norm_c2 : ‖c2‖ = 1 / 3 := by rw [c2, Complex.norm_real]; norm_num
lemma norm_c12 : ‖c1 - c2‖ = 2 / 3 := by
  rw [c1, c2, ← Complex.ofReal_sub, Complex.norm_real]; norm_num

lemma cD_cont : Continuous cD := Fo_cont
lemma cP_cont : Continuous cP := Fo_cont.comp ((Fh_cont r6).comp (Fh_cont r6))
lemma cA_cont : Continuous cA := FS_cont.comp (Esl_cont.comp (Fo_cont.comp (Fh_cont r6)))
lemma cD_inj : Function.Injective cD := Fo_inj
lemma cP_inj : Function.Injective cP := Fo_inj.comp ((Fh_inj r6).comp (Fh_inj r6))
lemma cA_inj : Function.Injective cA := FS_inj.comp (Esl_inj.comp (Fo_inj.comp (Fh_inj r6)))
lemma cD_surj : Function.Surjective cD := Fo_surj
lemma cP_surj : Function.Surjective cP := Fo_surj.comp ((Fh_surj r6).comp (Fh_surj r6))
lemma cA_surj : Function.Surjective cA := FS_surj.comp (Esl_surj.comp (Fo_surj.comp (Fh_surj r6)))

lemma cD_mem (z : ℂ) : cD z ∈ modelSurface 1 ↔ z ∈ OmD := by
  rw [mem_model1, cD, Fo_norm, G2_le_iff]; rfl

lemma Fo_hole (c : ℂ) (hc : ‖c‖ = 1 / 3) (w : ℂ) : 1 / 6 ≤ ‖Fo w - c‖ ↔ 1 / 6 ≤ ‖w - c‖ :=
  Fo_pres (fun z => 1 / 6 ≤ ‖z - c‖) (fun z hz => by
    have := norm_sub_norm_le z c
    linarith) w

lemma Fh_Ng2 (c : ℂ) (hc : ‖c‖ = 1 / 3) (w : ℂ) : Ng (Fh c (1 / 6) w) ≤ 2 ↔ Ng w ≤ 2 :=
  Fh_pres r6 (fun z => Ng z ≤ 2) (fun z hz => by
    have h1 := Ng_le z
    have h2 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
      have := norm_add_le (z - c) c
      simpa using this
    linarith) w

lemma cP_mem (z : ℂ) : cP z ∈ modelSurface 3 ↔ z ∈ OmP := by
  rw [mem_model3, cP, Fo_norm, G2_le_iff, Fo_hole c1 norm_c1, Fo_hole c2 norm_c2,
    Fh_Ng2 c1 norm_c1, Fh_Ng2 c2 norm_c2, Fh_norm r6, G1_ge_iff]
  have e1 : 1 / 6 ≤ ‖Fh c1 (1 / 6) (Fh c2 (1 / 6) z) - c2‖ ↔ 1 / 6 ≤ Ng (z - c2) := by
    rw [Fh_pres r6 (fun w => 1 / 6 ≤ ‖w - c2‖) (fun w hw => ?_), Fh_norm r6, G1_ge_iff]
    have h1 : ‖c1 - c2‖ ≤ ‖w - c1‖ + ‖w - c2‖ := by
      have := norm_sub_le (w - c2) (w - c1)
      rw [show w - c2 - (w - c1) = c1 - c2 by ring] at this
      linarith
    rw [norm_c12] at h1
    linarith
  have e2 : 1 / 6 ≤ Ng (Fh c2 (1 / 6) z - c1) ↔ 1 / 6 ≤ Ng (z - c1) :=
    Fh_pres r6 (fun w => 1 / 6 ≤ Ng (w - c1)) (fun w hw => by
      have h1 : ‖c1 - c2‖ ≤ ‖w - c1‖ + ‖w - c2‖ := by
        have := norm_sub_le (w - c2) (w - c1)
        rw [show w - c2 - (w - c1) = c1 - c2 by ring] at this
        linarith
      rw [norm_c12] at h1
      have := norm_le_Ng (w - c1)
      linarith) z
  rw [e1, e2]; rfl

lemma cA_mem (z : ℂ) : cA z ∈ modelSurface 2 ↔ z ∈ OmA := by
  rw [mem_model2, cA, FS_norm, GS_le_iff, GS_ge_iff, Esl_le_one, Esl_hole, Fo_norm, G2_le_iff]
  have : ((-(1 / 3 : ℝ) : ℝ) : ℂ) = c1 := by simp [c1]
  rw [show (-((1 / 3 : ℝ) : ℂ)) = c1 by simp [c1], Fo_hole c1 norm_c1, Fh_Ng2 c1 norm_c1,
    Fh_norm r6, G1_ge_iff]
  rfl

end Cap

end

noncomputable section
open Set Topology ModularFunctor

namespace Cap

def toC (u v : ℝ) : ℂ := ⟨(u - v / 2) / 6, s3 * v / 12⟩

lemma Ng_toC (u v : ℝ) : Ng (toC u v) = max (v - 2 * u) (max (u + v) (u - 2 * v)) / 6 := by
  have h3 := s3_sq
  have e1 : -2 * ((u - v / 2) / 6) = (v - 2 * u) / 6 := by ring
  have e2 : (u - v / 2) / 6 + s3 * (s3 * v / 12) = (u + v) / 6 := by
    linear_combination (v / 12) * h3
  have e3 : (u - v / 2) / 6 - s3 * (s3 * v / 12) = (u - 2 * v) / 6 := by
    linear_combination (-v / 12) * h3
  simp only [Ng, toC]
  rw [e1, e2, e3, max_div_div_right (by norm_num : (0:ℝ) ≤ 6),
    max_div_div_right (by norm_num : (0:ℝ) ≤ 6)]

lemma toC_sub_c1 (u v : ℝ) : toC u v - c1 = toC (u + 2) v := by
  apply Complex.ext
  · simp only [toC, c1, Complex.sub_re, Complex.ofReal_re]; ring
  · simp only [toC, c1, Complex.sub_im, Complex.ofReal_im]; ring

lemma toC_sub_c2 (u v : ℝ) : toC u v - c2 = toC (u - 2) v := by
  apply Complex.ext
  · simp only [toC, c2, Complex.sub_re, Complex.ofReal_re]; ring
  · simp only [toC, c2, Complex.sub_im, Complex.ofReal_im]; ring

lemma toC_inj {u v u' v' : ℝ} (h : toC u v = toC u' v') : u = u' ∧ v = v' := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [toC] at h1 h2
  have hv : v = v' := by
    have : s3 * (v - v') = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h s3_pos.ne'
    · linarith
  exact ⟨by subst hv; linarith, hv⟩

lemma toC_surj (z : ℂ) : ∃ u v : ℝ, toC u v = z := by
  refine ⟨6 * z.re + 2 * s3 * z.im, 4 * s3 * z.im, ?_⟩
  have h3 := s3_sq
  apply Complex.ext
  · simp only [toC]; ring
  · simp only [toC]; linear_combination (z.im / 3) * h3

def OmDuv (u v : ℝ) : Prop := u + v ≤ 12 ∧ v - 2 * u ≤ 12 ∧ u - 2 * v ≤ 12
def HoleA (u v : ℝ) : Prop := 1 ≤ (u + 2) + v ∨ 1 ≤ v - 2 * (u + 2) ∨ 1 ≤ (u + 2) - 2 * v
def HoleB (u v : ℝ) : Prop := 1 ≤ (u - 2) + v ∨ 1 ≤ v - 2 * (u - 2) ∨ 1 ≤ (u - 2) - 2 * v

lemma toC_mem_OmD (u v : ℝ) : toC u v ∈ OmD ↔ OmDuv u v := by
  simp only [OmD, Set.mem_ofPred_eq, Ng_toC, OmDuv]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 6), max_le_iff, max_le_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩

lemma hole_iff (u v : ℝ) :
    1 / 6 ≤ Ng (toC u v) ↔ (1 ≤ u + v ∨ 1 ≤ v - 2 * u ∨ 1 ≤ u - 2 * v) := by
  rw [Ng_toC, le_div_iff₀ (by norm_num : (0:ℝ) < 6), le_max_iff, le_max_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (by linarith))
  · rintro (h | h | h)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (by linarith))

lemma toC_mem_OmA (u v : ℝ) : toC u v ∈ OmA ↔ OmDuv u v ∧ HoleA u v := by
  have := toC_mem_OmD u v
  simp only [OmD, Set.mem_ofPred_eq] at this
  simp only [OmA, Set.mem_ofPred_eq, this, toC_sub_c1, hole_iff, HoleA]

lemma toC_mem_OmP (u v : ℝ) : toC u v ∈ OmP ↔ OmDuv u v ∧ HoleA u v ∧ HoleB u v := by
  have := toC_mem_OmD u v
  simp only [OmD, Set.mem_ofPred_eq] at this
  simp only [OmP, Set.mem_ofPred_eq, this, toC_sub_c1, toC_sub_c2, hole_iff, HoleA, HoleB]

def lam {N : ℕ} (pz : Fin N → ℤ × ℤ) (x : E N) : ℂ := toC (Ul pz x) (Vl pz x)

lemma lam_cont {N : ℕ} (pz : Fin N → ℤ × ℤ) : Continuous (lam pz) := by
  have h1 : Continuous (Ul pz) := LinearMap.continuous_of_finiteDimensional _
  have h2 : Continuous (Vl pz) := LinearMap.continuous_of_finiteDimensional _
  have : lam pz = fun x => (((Ul pz x - Vl pz x / 2) / 6 : ℝ) : ℂ) +
      ((s3 * Vl pz x / 12 : ℝ) : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp [lam, toC]
  rw [this]
  fun_prop

lemma lin_ge {N : ℕ} (pz : Fin N → ℤ × ℤ) (a b c : ℤ) (σ : Finset (Fin N))
    (h : ∀ i ∈ σ, c ≤ a * (pz i).1 + b * (pz i).2) (x : E N) (hx : x ∈ hullSet σ) :
    (c:ℝ) ≤ a * Ul pz x + b * Vl pz x := by
  have e : (a:ℝ) * Ul pz x + b * Vl pz x - c = ∑ i, x i * ((a:ℝ) * (pz i).1 + b * (pz i).2 - c) := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Ul_apply, Vl_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_mul, hx.2.1, one_mul]
    congr 1
    congr 1 <;> (apply Finset.sum_congr rfl; intro l _; ring)
  have : 0 ≤ ∑ i, x i * ((a:ℝ) * (pz i).1 + b * (pz i).2 - c) := by
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : i ∈ σ
    · have h' : (c:ℝ) ≤ (a:ℝ) * (pz i).1 + b * (pz i).2 := by exact_mod_cast h i hi
      exact mul_nonneg (hx.1 i) (by linarith)
    · rw [hx.2.2 i hi, zero_mul]
  linarith

/-- region check -/
def regB {N : ℕ} (pz : Fin N → ℤ × ℤ) (cs : List (ℤ × ℤ × ℤ)) (hs : List (List (ℤ × ℤ × ℤ)))
    (TL : List (Fin N × Fin N × Fin N)) : Bool :=
  TL.all fun t =>
    (cs.all fun m => [t.1, t.2.1, t.2.2].all fun i =>
      decide (m.2.2 ≤ m.1 * (pz i).1 + m.2.1 * (pz i).2)) &&
    hs.all fun h => h.any fun m => [t.1, t.2.1, t.2.2].all fun i =>
      decide (m.2.2 ≤ m.1 * (pz i).1 + m.2.1 * (pz i).2)

lemma reg_of_bool {N : ℕ} (pz : Fin N → ℤ × ℤ) (cs : List (ℤ × ℤ × ℤ))
    (hs : List (List (ℤ × ℤ × ℤ))) (TL : List (Fin N × Fin N × Fin N))
    (h : regB pz cs hs TL = true) (x : E N) (hx : x ∈ (canon (TL.map tri)).space) :
    (∀ m ∈ cs, (m.2.2:ℝ) ≤ m.1 * Ul pz x + m.2.1 * Vl pz x) ∧
    ∀ hl ∈ hs, ∃ m ∈ hl, (m.2.2:ℝ) ≤ m.1 * Ul pz x + m.2.1 * Vl pz x := by
  simp only [regB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rw [mem_canon_space] at hx
  obtain ⟨σ, hσ, hx⟩ := hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hσ
  obtain ⟨h1, h2⟩ := h t ht
  have hmem : ∀ i ∈ tri t, i ∈ [t.1, t.2.1, t.2.2] := fun i hi => by simpa [tri] using hi
  refine ⟨fun m hm => lin_ge pz _ _ _ _ (fun i hi => h1 m hm i (hmem i hi)) x hx, fun hl hhl => ?_⟩
  obtain ⟨m, hm, hm'⟩ := h2 hl hhl
  exact ⟨m, hm, lin_ge pz _ _ _ _ (fun i hi => hm' i (hmem i hi)) x hx⟩

def bigC : List (ℤ × ℤ × ℤ) := [(-1,-1,-12), (2,-1,-12), (-1,2,-12)]
def holeAC : List (ℤ × ℤ × ℤ) := [(1,1,-1), (-2,1,5), (1,-2,-1)]
def holeBC : List (ℤ × ℤ × ℤ) := [(1,1,3), (-2,1,-3), (1,-2,3)]

lemma regP : regB posP bigC [holeAC, holeBC] TP = true := by decide
lemma regA : regB posP bigC [holeAC] TA = true := by decide

lemma memP {x : E 9} (hx : x ∈ (canon (TP.map tri)).space) :
    OmDuv (Ul posP x) (Vl posP x) ∧ HoleA (Ul posP x) (Vl posP x) ∧ HoleB (Ul posP x) (Vl posP x) := by
  obtain ⟨h1, h2⟩ := reg_of_bool posP bigC [holeAC, holeBC] TP regP x hx
  have a1 := h1 (-1,-1,-12) (by simp [bigC])
  have a2 := h1 (2,-1,-12) (by simp [bigC])
  have a3 := h1 (-1,2,-12) (by simp [bigC])
  obtain ⟨m, hm, hm'⟩ := h2 holeAC (by simp)
  obtain ⟨m2, hm2, hm2'⟩ := h2 holeBC (by simp)
  push_cast at a1 a2 a3
  refine ⟨⟨by linarith, by linarith, by linarith⟩, ?_, ?_⟩
  · simp only [holeAC, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> push_cast at hm'
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · simp only [holeBC, List.mem_cons, List.not_mem_nil, or_false] at hm2
    rcases hm2 with rfl | rfl | rfl <;> push_cast at hm2'
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))

lemma memA {x : E 9} (hx : x ∈ (canon (TA.map tri)).space) :
    OmDuv (Ul posP x) (Vl posP x) ∧ HoleA (Ul posP x) (Vl posP x) := by
  obtain ⟨h1, h2⟩ := reg_of_bool posP bigC [holeAC] TA regA x hx
  have a1 := h1 (-1,-1,-12) (by simp [bigC])
  have a2 := h1 (2,-1,-12) (by simp [bigC])
  have a3 := h1 (-1,2,-12) (by simp [bigC])
  obtain ⟨m, hm, hm'⟩ := h2 holeAC (by simp)
  push_cast at a1 a2 a3
  refine ⟨⟨by linarith, by linarith, by linarith⟩, ?_⟩
  simp only [holeAC, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> push_cast at hm'
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

lemma tilingP : TilingOK posP certsA TP :=
  ⟨fun t ht => tilingA.1 t (List.mem_cons_of_mem _ ht),
    fun s hs t ht => tilingA.2 s (List.mem_cons_of_mem _ hs) t (List.mem_cons_of_mem _ ht)⟩

lemma surjP {u v : ℝ} (h : OmDuv u v) (hA : HoleA u v) (hB : HoleB u v) :
    ∃ x ∈ (canon (TP.map tri)).space, Ul posP x = u ∧ Vl posP x = v := by
  obtain ⟨t, ht, hin⟩ := coverP u v h.1 h.2.1 h.2.2 hA hB
  obtain ⟨x, hx, hU, hV⟩ := tiling_surj posP certsA TP tilingP u v t ht hin
  exact ⟨x, (mem_canon_space _ x).2 ⟨tri t, List.mem_map_of_mem ht, hx⟩, hU, hV⟩

lemma spaceP_sub_A {x : E 9} (hx : x ∈ (canon (TP.map tri)).space) :
    x ∈ (canon (TA.map tri)).space := by
  rw [mem_canon_space] at hx ⊢
  obtain ⟨σ, hσ, hx⟩ := hx
  exact ⟨σ, by simp only [TA, List.map_cons, List.mem_cons]; exact Or.inr hσ, hx⟩

lemma surjA {u v : ℝ} (h : OmDuv u v) (hA : HoleA u v) :
    ∃ x ∈ (canon (TA.map tri)).space, Ul posP x = u ∧ Vl posP x = v := by
  by_cases hB : HoleB u v
  · obtain ⟨x, hx, hU, hV⟩ := surjP h hA hB
    exact ⟨x, spaceP_sub_A hx, hU, hV⟩
  · simp only [HoleB, not_or, not_le] at hB
    have hin : InTri posP (6,7,8) u v := by
      norm_num [InTri, edgeFn, posP_6, posP_7, posP_8]
      exact ⟨by linarith, by linarith, by linarith⟩
    obtain ⟨x, hx, hU, hV⟩ := tiling_surj posP certsA TA tilingA u v (6,7,8) (by simp [TA]) hin
    exact ⟨x, (mem_canon_space _ x).2 ⟨tri (6,7,8), by simp [TA], hx⟩, hU, hV⟩

end Cap

end

noncomputable section
open Set Topology ModularFunctor
open scoped Classical

namespace Cap

lemma hullSet_compact {N : ℕ} (σ : Finset (Fin N)) : IsCompact (hullSet σ) := by
  have : hullSet σ = convexHull ℝ ((σ.map bvEmb : Finset (E N)) : Set (E N)) := by
    ext x; rw [mem_hull_iff]
  rw [this]
  exact Set.Finite.isCompact_convexHull ℝ (Finset.finite_toSet _)

instance canon_compact {N : ℕ} (L : List (Finset (Fin N))) : CompactSpace (canon L).space := by
  rw [← isCompact_iff_compactSpace, canon_space]
  exact (List.finite_toSet L).isCompact_biUnion fun σ _ => hullSet_compact σ

def mkChart {N n : ℕ} (L : List (Finset (Fin N))) (f : E N → ℂ) (hf : Continuous f)
    (hinj : ∀ x ∈ (canon L).space, ∀ y ∈ (canon L).space, f x = f y → x = y)
    (hmem : ∀ x ∈ (canon L).space, f x ∈ modelSurface n)
    (hsurj : ∀ z ∈ modelSurface n, ∃ x ∈ (canon L).space, f x = z) :
    (canon L).space ≃ₜ modelSurface n :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x : (canon L).space => (⟨f x, hmem x x.2⟩ : modelSurface n))
      ⟨fun x y h => Subtype.ext (hinj x x.2 y y.2 (congrArg Subtype.val h)),
        fun z => by
          obtain ⟨x, hx, hxz⟩ := hsurj z z.2
          exact ⟨⟨x, hx⟩, Subtype.ext hxz⟩⟩)
    (by
      show Continuous fun x : (canon L).space => (⟨f x, hmem x x.2⟩ : modelSurface n)
      exact (hf.comp continuous_subtype_val).subtype_mk _)

lemma mkChart_apply {N n : ℕ} (L : List (Finset (Fin N))) (f : E N → ℂ) (hf : Continuous f)
    (hinj : ∀ x ∈ (canon L).space, ∀ y ∈ (canon L).space, f x = f y → x = y)
    (hmem : ∀ x ∈ (canon L).space, f x ∈ modelSurface n)
    (hsurj : ∀ z ∈ modelSurface n, ∃ x ∈ (canon L).space, f x = z) (x : (canon L).space) :
    (mkChart L f hf hinj hmem hsurj x : ℂ) = f x := rfl

lemma lam_inj_A {x y : E 9} (hx : x ∈ (canon (TA.map tri)).space)
    (hy : y ∈ (canon (TA.map tri)).space) (h : lam posP x = lam posP y) : x = y := by
  obtain ⟨hU, hV⟩ := toC_inj h
  exact tiling_inj posP certsA TA tilingA x y hx hy hU hV

def chartP : (canon (TP.map tri)).space ≃ₜ modelSurface 3 :=
  mkChart _ (fun x => cP (lam posP x)) (cP_cont.comp (lam_cont _))
    (fun x hx y hy h => lam_inj_A (spaceP_sub_A hx) (spaceP_sub_A hy) (cP_inj h))
    (fun x hx => (cP_mem _).2 ((toC_mem_OmP _ _).2 (memP hx)))
    (fun z hz => by
      obtain ⟨w, rfl⟩ := cP_surj z
      obtain ⟨u, v, rfl⟩ := toC_surj w
      obtain ⟨h1, h2, h3⟩ := (toC_mem_OmP u v).1 ((cP_mem _).1 hz)
      obtain ⟨x, hx, hU, hV⟩ := surjP h1 h2 h3
      exact ⟨x, hx, by simp only [lam, hU, hV]⟩)

def chartA : (canon (TA.map tri)).space ≃ₜ modelSurface 2 :=
  mkChart _ (fun x => cA (lam posP x)) (cA_cont.comp (lam_cont _))
    (fun x hx y hy h => lam_inj_A hx hy (cA_inj h))
    (fun x hx => (cA_mem _).2 ((toC_mem_OmA _ _).2 (memA hx)))
    (fun z hz => by
      obtain ⟨w, rfl⟩ := cA_surj z
      obtain ⟨u, v, rfl⟩ := toC_surj w
      obtain ⟨h1, h2⟩ := (toC_mem_OmA u v).1 ((cA_mem _).1 hz)
      obtain ⟨x, hx, hU, hV⟩ := surjA h1 h2
      exact ⟨x, hx, by simp only [lam, hU, hV]⟩)

def posD : Fin 3 → ℤ × ℤ := ![(12,0),(0,12),(-12,-12)]
def TD : List (Fin 3 × Fin 3 × Fin 3) := [(0,1,2)]
lemma posD_0 : posD 0 = (12, 0) := rfl
lemma posD_1 : posD 1 = (0, 12) := rfl
lemma posD_2 : posD 2 = (-12, -12) := rfl
theorem tilingD : TilingOK posD [(0,0,0)] TD := tilingOK_of_bool _ _ _ (by decide)
lemma regD : regB posD bigC [] TD = true := by decide

def chartD : (canon (TD.map tri)).space ≃ₜ modelSurface 1 :=
  mkChart _ (fun x => cD (lam posD x)) (cD_cont.comp (lam_cont _))
    (fun x hx y hy h => by
      obtain ⟨hU, hV⟩ := toC_inj (cD_inj h)
      exact tiling_inj posD _ TD tilingD x y hx hy hU hV)
    (fun x hx => by
      obtain ⟨h1, -⟩ := reg_of_bool posD bigC [] TD regD x hx
      have a1 := h1 (-1,-1,-12) (by simp [bigC])
      have a2 := h1 (2,-1,-12) (by simp [bigC])
      have a3 := h1 (-1,2,-12) (by simp [bigC])
      push_cast at a1 a2 a3
      exact (cD_mem _).2 ((toC_mem_OmD _ _).2 ⟨by linarith, by linarith, by linarith⟩))
    (fun z hz => by
      obtain ⟨w, rfl⟩ := cD_surj z
      obtain ⟨u, v, rfl⟩ := toC_surj w
      obtain ⟨h1, h2, h3⟩ := (toC_mem_OmD u v).1 ((cD_mem _).1 hz)
      have hin : InTri posD (0,1,2) u v := by
        norm_num [InTri, edgeFn, posD_0, posD_1, posD_2]
        exact ⟨by linarith, by linarith, by linarith⟩
      obtain ⟨x, hx, hU, hV⟩ := tiling_surj posD _ TD tilingD u v (0,1,2) (by simp [TD]) hin
      exact ⟨x, (mem_canon_space _ x).2 ⟨tri (0,1,2), by simp [TD], hx⟩, by simp only [lam, hU, hV]⟩)

end Cap

end

noncomputable section
open Set Topology ModularFunctor Geometry Geometry.SimplicialComplex

namespace Cap

def edgeCount {N : ℕ} (TL : List (Fin N × Fin N × Fin N)) (i j : Fin N) : ℕ :=
  ((TL.map tri).filter (fun σ => i ∈ σ ∧ j ∈ σ)).length

end Cap

open scoped Classical

namespace Cap

def Pm {N : ℕ} (p : Fin 3 → Fin N) : (Fin 3 →₀ ℝ) →ₗ[ℝ] E N where
  toFun y := y 0 • bv (p 0) + y 1 • bv (p 1) + y 2 • bv (p 2)
  map_add' y z := by simp only [Finsupp.coe_add, Pi.add_apply]; module
  map_smul' a y := by simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module

lemma Pm_apply {N : ℕ} (p : Fin 3 → Fin N) (y : Fin 3 →₀ ℝ) :
    Pm p y = y 0 • bv (p 0) + y 1 • bv (p 1) + y 2 • bv (p 2) := rfl

lemma Pm_coord {N : ℕ} (p : Fin 3 → Fin N) (hp : Function.Injective p) (y : Fin 3 →₀ ℝ) (k : Fin 3) :
    (Pm p y) (p k) = y k := by
  simp only [Pm_apply, PiLp.add_apply, PiLp.smul_apply, bv_apply, smul_eq_mul]
  fin_cases k <;> simp [hp.eq_iff]

lemma Pm_coord_off {N : ℕ} (p : Fin 3 → Fin N) (y : Fin 3 →₀ ℝ) (l : Fin N) (hl : ∀ k, l ≠ p k) :
    (Pm p y) l = 0 := by
  simp [Pm_apply, bv_apply, hl 0, hl 1, hl 2]

lemma Pm_inj {N : ℕ} (p : Fin 3 → Fin N) (hp : Function.Injective p) : Function.Injective (Pm p) := by
  intro y z h
  ext k
  rw [← Pm_coord p hp y k, ← Pm_coord p hp z k, h]

lemma hullSet_mono {N : ℕ} {σ τ : Finset (Fin N)} (h : σ ⊆ τ) : hullSet σ ⊆ hullSet τ :=
  fun _ hx => ⟨hx.1, hx.2.1, fun i hi => hx.2.2 i (fun h' => hi (h h'))⟩

lemma Pm_mem_hull {N : ℕ} (p : Fin 3 → Fin N) (hp : Function.Injective p) (y : Fin 3 →₀ ℝ)
    (h0 : ∀ i, 0 ≤ y i) (h1 : ∑ i, y i = 1) (k : Fin 3) (hk : y k = 0) :
    Pm p y ∈ hullSet {p (k + 1), p (k + 2)} := by
  refine ⟨fun l => ?_, ?_, fun l hl => ?_⟩
  · simp only [Pm_apply, PiLp.add_apply, PiLp.smul_apply, bv_apply, smul_eq_mul]
    have := h0 0; have := h0 1; have := h0 2
    split_ifs <;> positivity
  · rw [Fin.sum_univ_three] at h1
    simp only [Pm_apply, PiLp.add_apply, PiLp.smul_apply, bv_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [h1]
  · by_cases hlk : ∃ k', l = p k'
    · obtain ⟨k', rfl⟩ := hlk
      rw [Pm_coord p hp]
      have : k' = k := by
        simp only [Finset.mem_insert, Finset.mem_singleton, hp.eq_iff, not_or] at hl
        fin_cases k <;> fin_cases k' <;> simp_all
      rw [this, hk]
    · exact Pm_coord_off p y l (fun k' h => hlk ⟨k', h⟩)

lemma hull_pair_Pm {N : ℕ} (p : Fin 3 → Fin N) (hp : Function.Injective p) (k : Fin 3) (x : E N)
    (hx : x ∈ hullSet {p (k + 1), p (k + 2)}) :
    ∃ y : Fin 3 →₀ ℝ, (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ y k = 0 ∧ Pm p y = x := by
  have hne : p (k + 1) ≠ p (k + 2) := hp.ne (by fin_cases k <;> decide)
  obtain ⟨s, hs0, hs1, rfl⟩ := (hullSet_pair hne x).1 hx
  refine ⟨(1 - s) • Finsupp.single (k + 1) 1 + s • Finsupp.single (k + 2) 1, fun i => ?_, ?_, ?_, ?_⟩
  · have : 0 ≤ 1 - s := by linarith
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    split_ifs <;> positivity
  · fin_cases k <;> simp [Fin.sum_univ_three, Finsupp.single_apply]
  · fin_cases k <;> simp
  · rw [map_add, map_smul, map_smul]
    congr 1
    · congr 1
      fin_cases k <;> simp [Pm_apply]
    · congr 1
      fin_cases k <;> simp [Pm_apply]

lemma tri_card {N : ℕ} (t : Fin N × Fin N × Fin N)
    (h : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) : (tri t).card = 3 := by
  rw [tri, Finset.card_insert_of_notMem (by simp [h.1, h.2.1]), Finset.card_pair h.2.2]

lemma card3_face {N : ℕ} (TL : List (Fin N × Fin N × Fin N))
    (hd : ∀ t ∈ TL, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) (w : Finset (E N))
    (hw : w ∈ (canon (TL.map tri)).faces) (hc : w.card = 3) :
    ∃ σ ∈ TL.map tri, w = σ.map bvEmb := by
  obtain ⟨s, ⟨-, σ, hσ, hsσ⟩, rfl⟩ := hw
  rw [Finset.card_map] at hc
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hσ
  have hcard := tri_card t (hd t ht)
  have : s = tri t := Finset.eq_of_subset_of_card_le hsσ (by omega)
  exact ⟨tri t, hσ, by rw [this]⟩

lemma nodup_len_one {α : Type*} (l : List α) (hnd : l.Nodup) (a : α) (ha : a ∈ l)
    (h : ∀ b ∈ l, b = a) : l.length = 1 := by
  match l, hnd, ha, h with
  | [], _, ha, _ => exact absurd ha (List.not_mem_nil)
  | [b], _, _, _ => rfl
  | b :: c :: l', hnd, _, h =>
    exfalso
    have h1 := h b (by simp)
    have h2 := h c (by simp)
    rw [List.nodup_cons] at hnd
    exact hnd.1 (by rw [h1, ← h2]; simp)

lemma face_of_mem {N : ℕ} (TL : List (Fin N × Fin N × Fin N))
    (hd : ∀ t ∈ TL, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) (σ : Finset (Fin N))
    (hσ : σ ∈ TL.map tri) : σ.map bvEmb ∈ (canon (TL.map tri)).faces ∧ (σ.map bvEmb).card = 3 := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hσ
  have hcard := tri_card t (hd t ht)
  refine ⟨⟨tri t, ⟨Finset.card_pos.1 (by omega), tri t, hσ, le_rfl⟩, rfl⟩, by rw [Finset.card_map, hcard]⟩

theorem mem_boundary_faces {N : ℕ} (TL : List (Fin N × Fin N × Fin N))
    (hd : ∀ t ∈ TL, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) (hnd : (TL.map tri).Nodup)
    (i j : Fin N) (hij : i ≠ j) :
    (({i, j} : Finset (Fin N)).map bvEmb ∈ ((canon (TL.map tri)).boundary 2).faces) ↔
      edgeCount TL i j = 1 := by
  have hcu : (({i, j} : Finset (Fin N)).map bvEmb).card = 2 := by
    rw [Finset.card_map, Finset.card_pair hij]
  have hiff : ∀ σ : Finset (Fin N), ({i, j} : Finset (Fin N)).map bvEmb ⊆ σ.map bvEmb ↔ (i ∈ σ ∧ j ∈ σ) := by
    intro σ
    rw [Finset.map_subset_map]
    simp [Finset.insert_subset_iff]
  have hfilter : ∀ σ, σ ∈ (TL.map tri).filter (fun σ => i ∈ σ ∧ j ∈ σ) ↔
      σ ∈ TL.map tri ∧ i ∈ σ ∧ j ∈ σ := by
    intro σ; simp [List.mem_filter]
  have hnd' : ((TL.map tri).filter (fun σ => i ∈ σ ∧ j ∈ σ)).Nodup := hnd.filter _
  constructor
  · rintro ⟨-, u, hu, hsub, hucard, w, ⟨hw, huw, hwc⟩, huniq⟩
    have hueq : u = ({i, j} : Finset (Fin N)).map bvEmb :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hucard, hcu])).symm
    subst hueq
    obtain ⟨σ, hσ, rfl⟩ := card3_face TL hd w hw hwc
    refine nodup_len_one _ hnd' σ ((hfilter σ).2 ⟨hσ, (hiff σ).1 huw⟩) (fun b hb => ?_)
    obtain ⟨hb1, hb2⟩ := (hfilter b).1 hb
    obtain ⟨hbf, hbc⟩ := face_of_mem TL hd b hb1
    have := huniq (b.map bvEmb) ⟨hbf, (hiff b).2 hb2, hbc⟩
    exact Finset.map_inj.1 this
  · intro h
    obtain ⟨σ, hσl⟩ := List.length_eq_one_iff.1 h
    have hσ : σ ∈ TL.map tri ∧ i ∈ σ ∧ j ∈ σ := (hfilter σ).1 (by rw [hσl]; simp)
    obtain ⟨hσf, hσc⟩ := face_of_mem TL hd σ hσ.1
    have hu : ({i, j} : Finset (Fin N)).map bvEmb ∈ (canon (TL.map tri)).faces :=
      (canon (TL.map tri)).down_closed hσf ((hiff σ).2 hσ.2) (by simp)
    refine ⟨hu, _, hu, le_rfl, hcu, σ.map bvEmb, ⟨hσf, (hiff σ).2 hσ.2, hσc⟩, ?_⟩
    rintro w ⟨hw, huw, hwc⟩
    obtain ⟨σ', hσ', rfl⟩ := card3_face TL hd w hw hwc
    have : σ' ∈ (TL.map tri).filter (fun σ => i ∈ σ ∧ j ∈ σ) := (hfilter σ').2 ⟨hσ', (hiff σ').1 huw⟩
    rw [hσl, List.mem_singleton] at this
    rw [this]

end Cap

end

noncomputable section
open Set Topology ModularFunctor Geometry Geometry.SimplicialComplex

namespace Cap

structure SurfOK {N : ℕ} {ι : Type} (TL : List (Fin N × Fin N × Fin N)) (pz : Fin N → ℤ × ℤ)
    (circ : ι → Fin 3 → Fin N) (inn : ι → Fin 3 → Fin N) : Prop where
  nd : (TL.map tri).Nodup
  dist : ∀ t ∈ TL, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  inj : ∀ c, Function.Injective (circ c)
  sg : ∀ c, ∀ k : Fin 3, sgn (TL.map tri) pz ![inn c k, circ c k, circ c (k + 1)] = 1
  disj : ∀ c c', c ≠ c' → ∀ k k' : Fin 3, circ c k ≠ circ c' k'
  bd : ∀ i j : Fin N, i ≠ j → (edgeCount TL i j = 1 ↔
    ∃ c, ∃ k : Fin 3, ({i, j} : Finset (Fin N)) = {circ c (k + 1), circ c (k + 2)})

end Cap

open scoped Classical

namespace Cap

section
variable {N : ℕ} {ι : Type} {TL : List (Fin N × Fin N × Fin N)} {pz : Fin N → ℤ × ℤ}
  {circ : ι → Fin 3 → Fin N} {inn : ι → Fin 3 → Fin N} (h : SurfOK TL pz circ inn)
include h

lemma SurfOK.edge_sub (c : ι) (k : Fin 3) :
    ∃ σ ∈ TL.map tri, ({circ c k, circ c (k + 1)} : Finset (Fin N)) ⊆ σ := by
  have := sgn_ne_zero (show sgn (TL.map tri) pz ![inn c k, circ c k, circ c (k + 1)] ≠ 0 by
    rw [h.sg c k]; norm_num)
  obtain ⟨-, -, -, σ, hσ, hsub⟩ := this
  refine ⟨σ, hσ, fun x hx => hsub ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp

lemma SurfOK.param_mem (c : ι) (y : Fin 3 →₀ ℝ)
    (hy : y ∈ (SimplicialComplex.stdSimplexBoundary 2).space) :
    Pm (circ c) y ∈ (canon (TL.map tri)).space := by
  obtain ⟨h0, h1, k, hk⟩ := (mem_stdBoundary2 y).1 hy
  obtain ⟨σ, hσ, hsub⟩ := h.edge_sub c (k + 1)
  rw [mem_canon_space]
  refine ⟨σ, hσ, hullSet_mono ?_ (Pm_mem_hull (circ c) (h.inj c) y h0 h1 k hk)⟩
  rwa [show k + 1 + 1 = k + 2 by fin_cases k <;> rfl] at hsub

lemma SurfOK.bdry_face (c : ι) (k : Fin 3) :
    ({bv (circ c k), bv (circ c (k + 1))} : Finset (E N)) ∈
      ((canon (TL.map tri)).boundary 2).faces := by
  have hne : circ c k ≠ circ c (k + 1) := (h.inj c).ne (by fin_cases k <;> decide)
  have e : ({bv (circ c k), bv (circ c (k + 1))} : Finset (E N)) =
      ({circ c k, circ c (k + 1)} : Finset (Fin N)).map bvEmb := by
    rw [Finset.map_insert, Finset.map_singleton]; rfl
  rw [e, mem_boundary_faces TL h.dist h.nd _ _ hne, h.bd _ _ hne]
  refine ⟨c, k + 2, ?_⟩
  fin_cases k <;> rfl

lemma SurfOK.boundary_space (x : E N) :
    x ∈ ((canon (TL.map tri)).boundary 2).space ↔
      ∃ c, ∃ y : Fin 3 →₀ ℝ, y ∈ (SimplicialComplex.stdSimplexBoundary 2).space ∧
        Pm (circ c) y = x := by
  constructor
  · intro hx
    obtain ⟨t, ⟨ht, u, hu, htu, hucard, huniq⟩, hxt⟩ := mem_space_iff.1 hx
    obtain ⟨e, he, rfl⟩ := hu
    rw [Finset.card_map] at hucard
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hucard
    have hbf : ({i, j} : Finset (Fin N)).map bvEmb ∈ ((canon (TL.map tri)).boundary 2).faces :=
      ⟨⟨_, he, rfl⟩, _, ⟨_, he, rfl⟩, le_rfl, by rw [Finset.card_map, hucard], huniq⟩
    obtain ⟨c, k, hck⟩ := (h.bd i j hij).1 ((mem_boundary_faces TL h.dist h.nd i j hij).1 hbf)
    have hxh : x ∈ hullSet {circ c (k + 1), circ c (k + 2)} := by
      rw [← hck, ← mem_hull_iff]
      exact convexHull_mono (by exact_mod_cast htu) hxt
    obtain ⟨y, h0, h1, hk, rfl⟩ := hull_pair_Pm (circ c) (h.inj c) k x hxh
    exact ⟨c, y, (mem_stdBoundary2 y).2 ⟨h0, h1, k, hk⟩, rfl⟩
  · rintro ⟨c, y, hy, rfl⟩
    obtain ⟨h0, h1, k, hk⟩ := (mem_stdBoundary2 y).1 hy
    have hmem := Pm_mem_hull (circ c) (h.inj c) y h0 h1 k hk
    have hf := h.bdry_face c (k + 1)
    rw [show k + 1 + 1 = k + 2 by fin_cases k <;> rfl] at hf
    refine mem_space_iff.2 ⟨_, hf, ?_⟩
    have e : ({bv (circ c (k + 1)), bv (circ c (k + 2))} : Finset (E N)) =
        ({circ c (k + 1), circ c (k + 2)} : Finset (Fin N)).map bvEmb := by
      rw [Finset.map_insert, Finset.map_singleton]; rfl
    rw [e, mem_hull_iff]
    exact hmem

end

def Vtx (k : Fin 3) : (SimplicialComplex.stdSimplexBoundary 2).space :=
  ⟨fs k, (mem_stdBoundary2 _).2 ⟨fun i => by simp only [fs, Finsupp.single_apply]; split_ifs <;> norm_num,
    by simp [fs], k + 1, by fin_cases k <;> simp [fs]⟩⟩

lemma Pm_fs {N : ℕ} (p : Fin 3 → Fin N) (k : Fin 3) : Pm p (fs k) = bv (p k) := by
  fin_cases k <;> simp [Pm_apply, fs]

section Planar

open PLIntersection

variable {N : ℕ}

/-- The tables express every crossing sign on the surface of a list of triangles as a coboundary in
the edge plus one in the dual edge. -/
abbrev IsCert (TL : List (Fin N × Fin N × Fin N)) (pz : Fin N → ℤ × ℤ)
    (U V : List (ℕ × ℕ × ℕ × ℤ)) : Prop :=
  IsCrossingTable (TL.map tri) (sgnB TL pz) U V

open scoped Classical in
/-- Tables as in `IsCert` force all crossing numbers of cycles to vanish. -/
theorem crossing_eq_zero_of_cert (TL : List (Fin N × Fin N × Fin N)) (pz : Fin N → ℤ × ℤ)
    (hM : (canon (TL.map tri)).IsCombinatorialManifoldWithBoundary 2)
    (hok : SgnOK (TL.map tri) pz) {U V : List (ℕ × ℕ × ℕ × ℤ)} (h : IsCert TL pz U V) :
    let P : PLManifold 2 (canon (TL.map tri)).space :=
      ⟨N, canon (TL.map tri), hM, Homeomorph.refl _⟩
    ∀ (c : Edge P →₀ ℝ), edgeSing P c ∈ Zc ℝ _ → ∀ (d : DualEdge P →₀ ℝ), dualSing P d ∈ Zc ℝ _ →
      crossing P (canonOrientation (TL.map tri) pz hok) c d = 0 := by
  intro P c hc d hd
  refine crossing_eq_zero_of_table P _ bvEmb (fun t ht => ?_) (fun s hs => ?_)
    (fun t _ u w a _ _ _ _ => ?_) h hc hd
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 ht
    exact Finset.card_le_three
  · obtain ⟨t, ⟨-, σ, hσ, hts⟩, rfl⟩ := (mem_canon_faces _ _).1 hs
    exact ⟨σ, hσ, Finset.map_subset_map.2 hts⟩
  · have hv : (![bv u, bv w, bv a] : Fin 3 → E N) = bv ∘ ![u, w, a] := by
      funext k; fin_cases k <;> rfl
    show oFun (TL.map tri) pz ![bv u, bv w, bv a] = _
    rw [hv, oFun_bv, ← sgn3_eq_sgnB]
    rfl

def certPU : List (ℕ × ℕ × ℕ × ℤ) :=
  [(1,9,6,1), (1,9,7,1), (1,9,8,1), (4,8,3,-1), (4,8,4,-1), (4,8,5,-1), (8,4,3,1), (8,4,4,1), (8,4,5,1), (9,1,6,-1), (9,1,7,-1), (9,1,8,-1)]

def certPV : List (ℕ × ℕ × ℕ × ℤ) :=
  [(0,6,1,1), (0,6,3,1), (6,0,1,-1), (6,0,3,-1), (0,7,1,1), (0,7,2,1), (0,7,3,1), (7,0,1,-1), (7,0,2,-1), (7,0,3,-1), (0,8,1,1), (8,0,1,-1), (1,3,4,-1), (1,3,5,-1), (1,3,7,-1), (3,1,4,1), (3,1,5,1), (3,1,7,1), (1,4,4,-1), (1,4,7,-1), (4,1,4,1), (4,1,7,1), (1,5,4,-1), (5,1,4,1), (1,7,4,-1), (1,7,5,-1), (1,7,6,-1), (1,7,7,-1), (1,7,8,-1), (1,7,9,-1), (1,7,10,-1), (7,1,4,1), (7,1,5,1), (7,1,6,1), (7,1,7,1), (7,1,8,1), (7,1,9,1), (7,1,10,1), (2,3,8,1), (3,2,8,-1), (3,7,8,-1), (3,7,9,-1), (3,7,10,-1), (7,3,8,1), (7,3,9,1), (7,3,10,1), (3,8,8,-1), (3,8,9,-1), (8,3,8,1), (8,3,9,1)]

def certAU : List (ℕ × ℕ × ℕ × ℤ) :=
  [(1,7,7,-1), (2,10,8,1), (3,4,6,1), (4,3,6,-1), (5,8,3,1), (5,8,4,1), (5,8,5,1), (7,1,7,1), (8,5,3,-1), (8,5,4,-1), (8,5,5,-1), (10,2,8,-1)]

def certAV : List (ℕ × ℕ × ℕ × ℤ) :=
  [(0,7,1,-1), (7,0,1,1), (0,8,2,1), (8,0,2,-1), (1,3,6,-1), (1,3,8,-1), (3,1,6,1), (3,1,8,1), (1,4,8,-1), (4,1,8,1), (2,3,5,1), (2,3,9,1), (3,2,5,-1), (3,2,9,-1), (2,5,5,1), (5,2,5,-1), (3,7,6,1), (3,7,7,1), (3,7,8,1), (7,3,6,-1), (7,3,7,-1), (7,3,8,-1), (3,8,5,-1), (3,8,9,-1), (3,8,10,-1), (8,3,5,1), (8,3,9,1), (8,3,10,1), (6,7,1,-1), (6,7,3,-1), (7,6,1,1), (7,6,3,1), (6,8,2,1), (6,8,4,1), (8,6,2,-1), (8,6,4,-1), (7,8,5,-1), (7,8,6,-1), (7,8,7,-1), (7,8,8,-1), (7,8,9,-1), (7,8,10,-1), (7,8,11,-1), (8,7,5,1), (8,7,6,1), (8,7,7,1), (8,7,8,1), (8,7,9,1), (8,7,10,1), (8,7,11,1)]

def certWU : List (ℕ × ℕ × ℕ × ℤ) :=
  [(1,9,6,1), (1,9,7,1), (1,9,8,1), (4,8,3,-1), (4,8,4,-1), (4,8,5,-1), (8,4,3,1), (8,4,4,1), (8,4,5,1), (9,1,6,-1), (9,1,7,-1), (9,1,8,-1)]

def certWV : List (ℕ × ℕ × ℕ × ℤ) :=
  [(0,6,1,1), (0,6,3,1), (6,0,1,-1), (6,0,3,-1), (0,7,1,1), (0,7,2,1), (0,7,3,1), (7,0,1,-1), (7,0,2,-1), (7,0,3,-1), (0,8,1,1), (8,0,1,-1), (1,3,4,-1), (1,3,5,-1), (1,3,7,-1), (3,1,4,1), (3,1,5,1), (3,1,7,1), (1,4,4,-1), (1,4,7,-1), (4,1,4,1), (4,1,7,1), (1,5,4,-1), (5,1,4,1), (1,7,4,-1), (1,7,5,-1), (1,7,6,-1), (1,7,7,-1), (1,7,8,-1), (1,7,9,-1), (1,7,10,-1), (7,1,4,1), (7,1,5,1), (7,1,6,1), (7,1,7,1), (7,1,8,1), (7,1,9,1), (7,1,10,1), (2,3,8,1), (3,2,8,-1), (3,7,8,-1), (3,7,9,-1), (3,7,10,-1), (7,3,8,1), (7,3,9,1), (7,3,10,1), (3,8,8,-1), (3,8,9,-1), (8,3,8,1), (8,3,9,1)]

end Planar

@[reducible] def mkSurf {N : ℕ} {ι : Type} (TL : List (Fin N × Fin N × Fin N)) (pz : Fin N → ℤ × ℤ)
    (circ : ι → Fin 3 → Fin N) (inn : ι → Fin 3 → Fin N) (h : SurfOK TL pz circ inn)
    (hM : (canon (TL.map tri)).IsCombinatorialManifoldWithBoundary 2)
    (hok : SgnOK (TL.map tri) pz) (hcert : ∃ U V, IsCert TL pz U V) : ExtendedSurface where
  carrier := (canon (TL.map tri)).space
  pl := ⟨N, canon (TL.map tri), hM, Homeomorph.refl _⟩
  orientation := canonOrientation (TL.map tri) pz hok
  boundaryIndex := ι
  param c y := ⟨Pm (circ c) y, h.param_mem c y y.2⟩
  param_injective c := fun y z hyz =>
    Subtype.ext (Pm_inj (circ c) (h.inj c) (congrArg Subtype.val hyz))
  param_isPLMap c := ⟨std_faces_finite3 _, SimplicialComplex.stdSimplexBoundary 2,
    std_faces_finite3 _, rfl, fun s _ => ⟨(Pm (circ c)).toAffineMap, fun x _ => rfl⟩⟩
  param_disjoint := by
    intro c c' hcc
    refine Set.disjoint_left.2 ?_
    rintro x ⟨y, rfl⟩ ⟨z, hz⟩
    have hzy : Pm (circ c') z = Pm (circ c) y := congrArg Subtype.val hz
    obtain ⟨h0, h1, -⟩ := (mem_stdBoundary2 (y : Fin 3 →₀ ℝ)).1 y.2
    have hy0 : ∀ k, (y : Fin 3 →₀ ℝ) k = 0 := by
      intro k
      rw [← Pm_coord (circ c) (h.inj c) y k, ← hzy]
      exact Pm_coord_off _ _ _ (fun k' => h.disj c c' hcc k k')
    simp [hy0] at h1
  iUnion_range_param := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Homeomorph.refl_apply, Set.image_id', Set.mem_ofPred_eq, id_eq]
    rw [h.boundary_space]
    constructor
    · rintro ⟨c, y, rfl⟩; exact ⟨c, y, y.2, rfl⟩
    · rintro ⟨c, y, hy, hx⟩; exact ⟨c, ⟨y, hy⟩, Subtype.ext hx⟩
  param_orientation c := by
    refine ⟨Finset.univ.image (fun k : Fin 3 => (Vtx k, Vtx (k + 1))), fun z => ?_, ?_⟩
    · obtain ⟨h0, h1, k, hk⟩ := (mem_stdBoundary2 (z : Fin 3 →₀ ℝ)).1 z.2
      refine ⟨(Vtx (k + 1), Vtx (k + 2)), Finset.mem_image.2 ⟨k + 1, Finset.mem_univ _, by
        rw [show k + 1 + 1 = k + 2 by fin_cases k <;> rfl]⟩, ?_⟩
      refine ⟨(z : Fin 3 →₀ ℝ) (k + 1), (z : Fin 3 →₀ ℝ) (k + 2), h0 _, h0 _, ?_, ?_⟩
      · rw [Fin.sum_univ_three] at h1
        fin_cases k <;> simp_all
        linarith
      · ext i
        simp only [Vtx, fs, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
          Finsupp.single_apply, smul_eq_mul]
        fin_cases k <;> fin_cases i <;> simp_all
    · intro xy hxy
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hxy
      refine ⟨⟨k, 0, 1, le_rfl, zero_lt_one, le_rfl, by simp [Vtx, fs], by simp [Vtx, fs]⟩,
        bv (inn c k), bv (circ c k), bv (circ c (k + 1)), ?_, h.bdry_face c k, ?_⟩
      · have e : (![bv (inn c k), bv (circ c k), bv (circ c (k + 1))] : Fin 3 → E N) =
            bv ∘ ![inn c k, circ c k, circ c (k + 1)] := by
          funext i; fin_cases i <;> rfl
        show oFun _ _ _ = 1
        rw [e, oFun_bv, h.sg c k]
      · refine ⟨0, 1, le_rfl, zero_lt_one, le_rfl, ?_, ?_⟩
        · simp only [AffineMap.lineMap_apply_zero]; exact Pm_fs _ _
        · simp only [AffineMap.lineMap_apply_one]; exact Pm_fs _ _
  form := 0
  form_isAlt := fun _ => rfl
  form_isPLIntersectionForm := (PLIntersection.isPLIntersectionForm_zero_iff _ _).2
    fun c hc d hd => by
      obtain ⟨U, V, h⟩ := hcert
      exact crossing_eq_zero_of_cert TL pz hM hok h c hc d hd
  lagrangian := ⊤
  maximal_isotropic := ⟨fun _ _ _ _ => rfl, fun _ _ _ => le_top⟩

end Cap

end

noncomputable section
open Set Topology ModularFunctor Geometry Geometry.SimplicialComplex

namespace Cap

def circP : Fin 3 → Fin 3 → Fin 9 := ![![0,1,2], ![3,5,4], ![6,8,7]]
def innP : Fin 3 → Fin 3 → Fin 9 := ![![7,5,8], ![2,1,1], ![0,3,0]]
def circA : Fin 2 → Fin 3 → Fin 9 := ![![0,1,2], ![3,5,4]]
def innA : Fin 2 → Fin 3 → Fin 9 := ![![7,5,8], ![2,1,1]]
def circD : Fin 1 → Fin 3 → Fin 3 := ![![0,1,2]]
def innD : Fin 1 → Fin 3 → Fin 3 := ![![2,0,1]]
def TW : List (Fin 12 × Fin 12 × Fin 12) := [(0,1,7),(0,8,2),(0,7,6),(0,6,8),(1,2,5),(1,4,3),(1,3,7),(1,5,4),(2,3,5),(2,8,3),(3,8,7),(9,10,11)]
def posW : Fin 12 → ℤ × ℤ := ![(12,0),(0,12),(-12,-12),(-1,0),(-2,1),(-3,-1),(3,0),(2,1),(1,-1),(12,0),(0,12),(-12,-12)]
def circW : Fin 3 ⊕ Fin 1 → Fin 3 → Fin 12 := Sum.elim ![![0,1,2], ![3,5,4], ![6,8,7]] ![![9,10,11]]
def innW : Fin 3 ⊕ Fin 1 → Fin 3 → Fin 12 := Sum.elim ![![7,5,8], ![2,1,1], ![0,3,0]] ![![11,9,10]]

def dataP' : Fin 9 → Bool × List (Fin 9) :=
  ![(false,[1,7,6,8,2]),(false,[0,7,3,4,5,2]),(false,[0,8,3,5,1]),(false,[4,1,7,8,2,5]),(false,[3,1,5]),(false,[3,2,1,4]),(false,[7,0,8]),(false,[6,0,1,3,8]),(false,[6,0,2,3,7])]
def dataA' : Fin 9 → Bool × List (Fin 9) :=
  ![(false,[1,7,6,8,2]),(false,[0,7,3,4,5,2]),(false,[0,8,3,5,1]),(false,[4,1,7,8,2,5]),(false,[3,1,5]),(false,[3,2,1,4]),(true,[0,7,8]),(true,[0,1,3,8,6]),(true,[0,2,3,7,6])]
def dataD' : Fin 3 → Bool × List (Fin 3) := ![(false,[1,2]),(false,[0,2]),(false,[0,1])]
def dataW' : Fin 12 → Bool × List (Fin 12) :=
  ![(false,[1,7,6,8,2]),(false,[0,7,3,4,5,2]),(false,[0,8,3,5,1]),(false,[4,1,7,8,2,5]),(false,[3,1,5]),(false,[3,2,1,4]),(false,[7,0,8]),(false,[6,0,1,3,8]),(false,[6,0,2,3,7]),(false,[10,11]),(false,[9,11]),(false,[9,10])]

theorem manP : (canon (TP.map tri)).IsCombinatorialManifoldWithBoundary 2 :=
  canon_isManifold _ 0 dataP' (by decide)
theorem manA : (canon (TA.map tri)).IsCombinatorialManifoldWithBoundary 2 :=
  canon_isManifold _ 0 dataA' (by decide)
theorem manD : (canon (TD.map tri)).IsCombinatorialManifoldWithBoundary 2 :=
  canon_isManifold _ 0 dataD' (by decide)
theorem manW : (canon (TW.map tri)).IsCombinatorialManifoldWithBoundary 2 :=
  canon_isManifold _ 0 dataW' (by decide)

theorem sgnP : SgnOK (TP.map tri) posP := sgnOK_of_bool _ _ (by decide)
theorem sgnA : SgnOK (TA.map tri) posP := sgnOK_of_bool _ _ (by decide)
theorem sgnD : SgnOK (TD.map tri) posD := sgnOK_of_bool _ _ (by decide)
theorem sgnW : SgnOK (TW.map tri) posW := sgnOK_of_bool _ _ (by decide)

theorem surfOK_P : SurfOK TP posP circP innP :=
  ⟨by decide, fun t ht => ⟨(tilingP.1 t ht).1, (tilingP.1 t ht).2.1, (tilingP.1 t ht).2.2.1⟩,
    by decide, by decide, by decide, by decide⟩
theorem surfOK_A : SurfOK TA posP circA innA :=
  ⟨by decide, fun t ht => ⟨(tilingA.1 t ht).1, (tilingA.1 t ht).2.1, (tilingA.1 t ht).2.2.1⟩,
    by decide, by decide, by decide, by decide⟩
theorem surfOK_D : SurfOK TD posD circD innD :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
set_option maxRecDepth 8000 in
theorem surfOK_W : SurfOK TW posW circW innW :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

end Cap

end

noncomputable section
open Set Topology ModularFunctor Geometry Geometry.SimplicialComplex ComplexConjugate

namespace Cap

def tau (y : Fin 3 →₀ ℝ) : ℂ := toC (6 * (y 0 - y 2)) (6 * (y 1 - y 2))
def tauc (y : Fin 3 →₀ ℝ) : ℂ := toC (6 * (y 0 - y 1)) (6 * (y 2 - y 1))

lemma tauc_eq (y : Fin 3 →₀ ℝ) : tauc y = conj (tau y) := by
  apply Complex.ext
  · simp only [tauc, tau, toC, Complex.conj_re]; ring
  · simp only [tauc, tau, toC, Complex.conj_im]; ring

lemma Ng_conj (w : ℂ) : Ng (conj w) = Ng w := by
  simp only [Ng, Complex.conj_re, Complex.conj_im]
  rw [max_comm (w.re + s3 * -w.im)]
  congr 2 <;> ring

lemma Ng_tau {y : Fin 3 →₀ ℝ} (hy : y ∈ (SimplicialComplex.stdSimplexBoundary 2).space) :
    Ng (tau y) = 1 := by
  obtain ⟨h0, h1, k, hk⟩ := (mem_stdBoundary2 y).1 hy
  rw [Fin.sum_univ_three] at h1
  have y0 := h0 0; have y1 := h0 1; have y2 := h0 2
  rw [tau, Ng_toC, div_eq_one_iff_eq (by norm_num)]
  apply le_antisymm
  · exact max_le (by linarith) (max_le (by linarith) (by linarith))
  · fin_cases k
    · exact le_max_of_le_left (by simp only [Fin.zero_eta] at hk; linarith)
    · exact le_max_of_le_right (le_max_of_le_right (by simp only [Fin.mk_one] at hk; linarith))
    · exact le_max_of_le_right (le_max_of_le_left (by simp only [Fin.reduceFinMk] at hk; linarith))

lemma tau_norm_pos {y : Fin 3 →₀ ℝ} (hy : y ∈ (SimplicialComplex.stdSimplexBoundary 2).space) :
    0 < ‖tau y‖ := by
  have := Ng_le (tau y)
  rw [Ng_tau hy] at this
  linarith

def nu (y : Fin 3 →₀ ℝ) : ℂ := (1 / ‖tau y‖) • tau y

lemma nu_norm {y : Fin 3 →₀ ℝ} (hy : y ∈ (SimplicialComplex.stdSimplexBoundary 2).space) :
    ‖nu y‖ = 1 := by
  have := tau_norm_pos hy
  rw [nu, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div_mul_cancel this.ne']

lemma conj_nu (y : Fin 3 →₀ ℝ) : conj (nu y) = (1 / ‖tau y‖) • tauc y := by
  rw [nu, tauc_eq, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]

lemma toC_smul (a u v : ℝ) : toC (a * u) (a * v) = a • toC u v := by
  apply Complex.ext
  · simp only [toC, Complex.smul_re, smul_eq_mul]; ring
  · simp only [toC, Complex.smul_im, smul_eq_mul]; ring

lemma tau_inj {y z : Fin 3 →₀ ℝ} (hy : y ∈ (SimplicialComplex.stdSimplexBoundary 2).space)
    (hz : z ∈ (SimplicialComplex.stdSimplexBoundary 2).space) (h : tau y = tau z) : y = z := by
  obtain ⟨-, h1, -⟩ := (mem_stdBoundary2 y).1 hy
  obtain ⟨-, h1', -⟩ := (mem_stdBoundary2 z).1 hz
  rw [Fin.sum_univ_three] at h1 h1'
  obtain ⟨hu, hv⟩ := toC_inj h
  ext k
  fin_cases k
  · show y 0 = z 0; linarith
  · show y 1 = z 1; linarith
  · show y 2 = z 2; linarith

lemma nu_inj {y z : Fin 3 →₀ ℝ} (hy : y ∈ (SimplicialComplex.stdSimplexBoundary 2).space)
    (hz : z ∈ (SimplicialComplex.stdSimplexBoundary 2).space) (h : nu y = nu z) : y = z := by
  have hy' := tau_norm_pos hy
  have hz' := tau_norm_pos hz
  have e : tau y = (‖tau y‖ / ‖tau z‖) • tau z := by
    have h' : (1 / ‖tau y‖) • tau y = (1 / ‖tau z‖) • tau z := h
    have := congrArg (fun w : ℂ => ‖tau y‖ • w) h'
    simp only [smul_smul] at this
    rw [mul_one_div_cancel hy'.ne', one_smul] at this
    rw [mul_one_div] at this; exact this
  have hN := congrArg Ng e
  rw [Ng_smul _ (by positivity), Ng_tau hy, Ng_tau hz, mul_one] at hN
  rw [← hN, one_smul] at e
  exact tau_inj hy hz e

lemma nu_surj (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ y : Fin 3 →₀ ℝ, y ∈ (SimplicialComplex.stdSimplexBoundary 2).space ∧ nu y = z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hNpos := Ng_pos hz0
  obtain ⟨u, v, huv⟩ := toC_surj ((1 / Ng z) • z)
  have hN : Ng (toC u v) = 1 := by
    rw [huv, Ng_smul _ (by positivity), one_div_mul_cancel hNpos.ne']
  rw [Ng_toC, div_eq_one_iff_eq (by norm_num)] at hN
  have m1 : v - 2 * u ≤ 6 := hN ▸ le_max_left _ _
  have m2 : u + v ≤ 6 := hN ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have m3 : u - 2 * v ≤ 6 := hN ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  set y : Fin 3 →₀ ℝ := ((1 - (v - 2 * u) / 6) / 3) • fs 0 + ((1 - (u - 2 * v) / 6) / 3) • fs 1 +
    ((1 - (u + v) / 6) / 3) • fs 2 with hydef
  have e0 : y 0 = (1 - (v - 2 * u) / 6) / 3 := by simp [hydef, fs]
  have e1 : y 1 = (1 - (u - 2 * v) / 6) / 3 := by simp [hydef, fs]
  have e2 : y 2 = (1 - (u + v) / 6) / 3 := by simp [hydef, fs]
  have hy : y ∈ (SimplicialComplex.stdSimplexBoundary 2).space := by
    rw [mem_stdBoundary2]
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · show 0 ≤ y 0; rw [e0]; linarith
      · show 0 ≤ y 1; rw [e1]; linarith
      · show 0 ≤ y 2; rw [e2]; linarith
    · rw [Fin.sum_univ_three, e0, e1, e2]; ring
    · rcases max_choice (v - 2 * u) (max (u + v) (u - 2 * v)) with h | h
      · exact ⟨0, by rw [e0]; rw [h] at hN; linarith⟩
      · rcases max_choice (u + v) (u - 2 * v) with h' | h'
        · exact ⟨2, by rw [e2]; rw [h, h'] at hN; linarith⟩
        · exact ⟨1, by rw [e1]; rw [h, h'] at hN; linarith⟩
  have htau : tau y = (1 / Ng z) • z := by
    rw [tau, e0, e1, e2, ← huv]
    congr 1 <;> ring
  refine ⟨y, hy, ?_⟩
  have hn : ‖tau y‖ = 1 / Ng z := by
    rw [htau, norm_smul, hz, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [nu, hn, htau, smul_smul]
  have : 1 / (1 / Ng z) * (1 / Ng z) = 1 := by field_simp
  rw [this, one_smul]

def circleEquiv : stdPLCircle ≃ Circle :=
  Equiv.ofBijective (fun y => (⟨nu y, by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm]
      exact nu_norm y.2⟩ : Circle))
    ⟨fun y z h => Subtype.ext (nu_inj y.2 z.2 (congrArg Subtype.val h)),
      fun z => by
        obtain ⟨y, hy, hyz⟩ := nu_surj z z.norm_coe
        exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩⟩

lemma circleEquiv_coe (y : stdPLCircle) : (circleEquiv y : ℂ) = nu y := rfl

end Cap

end

noncomputable section
open Set Topology ModularFunctor Geometry Geometry.SimplicialComplex ComplexConjugate

namespace Cap

lemma norm_half_s3 (e : ℝ) (he : e = s3 / 2 ∨ e = -(s3 / 2)) : ‖(⟨-(1/2), e⟩ : ℂ)‖ = 1 := by
  have h3 := s3_sq
  have : ‖(⟨-(1/2), e⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    rcases he with rfl | rfl <;> simp only <;> nlinarith
  nlinarith [norm_nonneg (⟨-(1/2), e⟩ : ℂ)]

lemma exp_two_pi_third : Complex.exp (((2 * Real.pi * ((1:ℕ):ℝ) / 3 : ℝ) : ℂ) * Complex.I) = ⟨-(1/2), s3 / 2⟩ := by
  have e : (2 * Real.pi * ((1:ℕ):ℝ) / 3 : ℝ) = Real.pi - Real.pi / 3 := by push_cast; ring
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, e, Real.cos_pi_sub, Real.cos_pi_div_three]
  · rw [Complex.exp_ofReal_mul_I_im, e, Real.sin_pi_sub, Real.sin_pi_div_three]; rfl

lemma exp_four_pi_third : Complex.exp (((2 * Real.pi * ((2:ℕ):ℝ) / 3 : ℝ) : ℂ) * Complex.I) = ⟨-(1/2), -(s3 / 2)⟩ := by
  have e : (2 * Real.pi * ((2:ℕ):ℝ) / 3 : ℝ) = Real.pi / 3 + Real.pi := by push_cast; ring
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, e, Real.cos_add_pi, Real.cos_pi_div_three]
  · rw [Complex.exp_ofReal_mul_I_im, e, Real.sin_add_pi, Real.sin_pi_div_three]; rfl

lemma nu_single0 : nu (Finsupp.single (0 : Fin 3) (1:ℝ)) = 1 := by
  have e : tau (Finsupp.single (0 : Fin 3) (1:ℝ)) = 1 := by
    apply Complex.ext <;> simp [tau, toC]
  rw [nu, e]; simp

lemma nu_single1 : nu (Finsupp.single (1 : Fin 3) (1:ℝ)) = ⟨-(1/2), s3 / 2⟩ := by
  have e : tau (Finsupp.single (1 : Fin 3) (1:ℝ)) = ⟨-(1/2), s3 / 2⟩ := by
    apply Complex.ext <;> simp [tau, toC] <;> ring
  rw [nu, e, norm_half_s3 _ (Or.inl rfl)]; simp

lemma nu_single2 : nu (Finsupp.single (2 : Fin 3) (1:ℝ)) = ⟨-(1/2), -(s3 / 2)⟩ := by
  have e : tau (Finsupp.single (2 : Fin 3) (1:ℝ)) = ⟨-(1/2), -(s3 / 2)⟩ := by
    apply Complex.ext <;> simp [tau, toC] <;> ring
  rw [nu, e, norm_half_s3 _ (Or.inr rfl)]; simp

lemma circle_vertex' (x : stdPLCircle) (k : Fin (2 + 1))
    (hx : (x : Fin (2 + 1) →₀ ℝ) = Finsupp.single k 1) :
    circleEquiv x = Circle.exp (2 * Real.pi * (k : ℕ) / 3) := by
  apply Circle.ext
  rw [circleEquiv_coe, Circle.coe_exp, hx]
  fin_cases k
  · exact nu_single0.trans (by simp)
  · exact nu_single1.trans exp_two_pi_third.symm
  · exact nu_single2.trans exp_four_pi_third.symm

lemma reflect_coord (t : stdPLCircle) (k : Fin 3) :
    (stdPLCircle.reflect t : Fin (2 + 1) →₀ ℝ) k = (t : Fin (2 + 1) →₀ ℝ) (Equiv.swap 1 2 k) := by
  show (stdPLCircle.reflectLinear (t : Fin (2 + 1) →₀ ℝ)) k = _
  rw [stdPLCircle.reflectLinear_apply, Finsupp.equivMapDomain_apply, Equiv.symm_swap]

lemma tau_reflect (t : stdPLCircle) : tau (stdPLCircle.reflect t : Fin (2 + 1) →₀ ℝ) = tauc t := by
  have h0 := reflect_coord t 0
  have h1 := reflect_coord t 1
  have h2 := reflect_coord t 2
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h1 h2
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at h0
  simp only [tau, tauc]
  rw [h0, h1, h2]

lemma circle_reflect' (t : stdPLCircle) :
    (circleEquiv (stdPLCircle.reflect t) : ℂ) = conj (circleEquiv t : ℂ) := by
  rw [circleEquiv_coe, circleEquiv_coe, conj_nu, nu, tau_reflect, tauc_eq, Complex.norm_conj]

end Cap

end

noncomputable section
open Set Topology ModularFunctor Geometry Geometry.SimplicialComplex ComplexConjugate

namespace Cap

section
variable {y : Fin 3 →₀ ℝ} (hy : y ∈ (SimplicialComplex.stdSimplexBoundary 2).space)
include hy

lemma sum_one : y 0 + y 1 + y 2 = 1 := by
  have := ((mem_stdBoundary2 y).1 hy).2.1
  rwa [Fin.sum_univ_three] at this

lemma lam_outer_P : lam posP (Pm ![0,1,2] y) = (2:ℝ) • tau y := by
  have h1 := sum_one hy
  rw [tau, ← toC_smul, lam]
  congr 1
  · simp [Pm_apply, Ul_bv, posP_0, posP_1, posP_2]; ring
  · simp [Pm_apply, Vl_bv, posP_0, posP_1, posP_2]; ring

lemma lam_outer_D : lam posD (Pm ![0,1,2] y) = (2:ℝ) • tau y := by
  have h1 := sum_one hy
  rw [tau, ← toC_smul, lam]
  congr 1
  · simp [Pm_apply, Ul_bv, posD_0, posD_1, posD_2]; ring
  · simp [Pm_apply, Vl_bv, posD_0, posD_1, posD_2]; ring

lemma lam_hole1 : lam posP (Pm ![3,5,4] y) = c1 + (1 / 6 : ℝ) • tauc y := by
  have h1 := sum_one hy
  have hU : Ul posP (Pm ![3,5,4] y) = -y 0 - 3 * y 1 - 2 * y 2 := by
    simp [Pm_apply, Ul_bv, posP_3, posP_4, posP_5]; ring
  have hV : Vl posP (Pm ![3,5,4] y) = -y 1 + y 2 := by
    simp [Pm_apply, Vl_bv, posP_3, posP_4, posP_5]
  rw [lam, hU, hV, tauc, ← toC_smul, ← sub_eq_iff_eq_add', toC_sub_c1]
  congr 1 <;> linarith

lemma lam_hole2 : lam posP (Pm ![6,8,7] y) = c2 + (1 / 6 : ℝ) • tauc y := by
  have h1 := sum_one hy
  have hU : Ul posP (Pm ![6,8,7] y) = 3 * y 0 + y 1 + 2 * y 2 := by
    simp [Pm_apply, Ul_bv, posP_6, posP_7, posP_8]; ring
  have hV : Vl posP (Pm ![6,8,7] y) = -y 1 + y 2 := by
    simp [Pm_apply, Vl_bv, posP_6, posP_7, posP_8]
  rw [lam, hU, hV, tauc, ← toC_smul, ← sub_eq_iff_eq_add', toC_sub_c2]
  congr 1 <;> linarith

lemma norm_two_tau : 1 ≤ ‖(2:ℝ) • tau y‖ := by
  have := Ng_le ((2:ℝ) • tau y)
  rw [Ng_smul _ (by norm_num), Ng_tau hy] at this
  linarith

lemma Fo_two_tau : Fo ((2:ℝ) • tau y) = nu y := by
  have hN : Ng ((2:ℝ) • tau y) = 2 := by rw [Ng_smul _ (by norm_num), Ng_tau hy]; norm_num
  have hpos := tau_norm_pos hy
  rw [Fo_bdry hN, nu, norm_smul, smul_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  congr 1
  field_simp

lemma Fh_two_tau (c : ℂ) (hc : ‖c‖ = 1 / 3) : Fh c (1 / 6) ((2:ℝ) • tau y) = (2:ℝ) • tau y := by
  apply Fh_far
  have := norm_sub_norm_le ((2:ℝ) • tau y) c
  have := norm_two_tau hy
  linarith

omit hy in
lemma norm_tauc : ‖tauc y‖ = ‖tau y‖ := by rw [tauc_eq, Complex.norm_conj]

lemma Fh_hole (c : ℂ) : Fh c (1 / 6) (c + (1 / 6 : ℝ) • tauc y) = c + (1 / 6 : ℝ) • conj (nu y) := by
  have hpos := tau_norm_pos hy
  have hN : Ng (c + (1 / 6 : ℝ) • tauc y - c) = 1 / 6 := by
    rw [add_sub_cancel_left, Ng_smul _ (by norm_num), tauc_eq, Ng_conj, Ng_tau hy, mul_one]
  rw [Fh_bdry hN, add_sub_cancel_left, conj_nu, norm_smul, norm_tauc, smul_smul, smul_smul,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 6)]
  congr 2
  field_simp

lemma norm_conj_nu : ‖(1 / 6 : ℝ) • conj (nu y)‖ = 1 / 6 := by
  rw [norm_smul, Complex.norm_conj, nu_norm hy]; norm_num

lemma cD_outer : cD ((2:ℝ) • tau y) = nu y := Fo_two_tau hy

lemma cP_outer : cP ((2:ℝ) • tau y) = nu y := by
  rw [cP, Fh_two_tau hy c2 norm_c2, Fh_two_tau hy c1 norm_c1, Fo_two_tau hy]

lemma cA_outer : cA ((2:ℝ) • tau y) = nu y := by
  rw [cA, Fh_two_tau hy c1 norm_c1, Fo_two_tau hy, Esl_far (by rw [nu_norm hy]),
    FS_far (by rw [nu_norm hy]; norm_num)]

lemma cP_hole1 : cP (c1 + (1 / 6 : ℝ) • tauc y) = c1 + (1 / 6 : ℝ) • conj (nu y) := by
  have h6 := norm_conj_nu hy
  have hf : Fh c2 (1 / 6) (c1 + (1 / 6 : ℝ) • tauc y) = c1 + (1 / 6 : ℝ) • tauc y := by
    apply Fh_far
    have h1 : ‖c1 - c2‖ ≤ ‖c1 + (1 / 6 : ℝ) • tauc y - c2‖ + ‖(1 / 6 : ℝ) • tauc y‖ := by
      have := norm_sub_le (c1 + (1 / 6 : ℝ) • tauc y - c2) ((1 / 6 : ℝ) • tauc y)
      rwa [show c1 + (1 / 6 : ℝ) • tauc y - c2 - (1 / 6 : ℝ) • tauc y = c1 - c2 by ring] at this
    have h2 : ‖(1 / 6 : ℝ) • tauc y‖ ≤ 1 / 6 := by
      have := norm_le_Ng ((1 / 6 : ℝ) • tauc y)
      rw [Ng_smul _ (by norm_num)] at this
      rw [tauc_eq, Ng_conj, Ng_tau hy, mul_one] at this
      rw [tauc_eq]; exact this
    rw [norm_c12] at h1
    linarith
  rw [cP, hf, Fh_hole hy, Fo_near]
  have := norm_add_le c1 ((1 / 6 : ℝ) • conj (nu y))
  rw [norm_c1, h6] at this
  linarith

lemma cP_hole2 : cP (c2 + (1 / 6 : ℝ) • tauc y) = c2 + (1 / 6 : ℝ) • conj (nu y) := by
  have h6 := norm_conj_nu hy
  have hf : Fh c1 (1 / 6) (c2 + (1 / 6 : ℝ) • conj (nu y)) = c2 + (1 / 6 : ℝ) • conj (nu y) := by
    apply Fh_far
    have h1 : ‖c1 - c2‖ ≤ ‖c2 + (1 / 6 : ℝ) • conj (nu y) - c1‖ + ‖(1 / 6 : ℝ) • conj (nu y)‖ := by
      have := norm_sub_le ((1 / 6 : ℝ) • conj (nu y)) (c2 + (1 / 6 : ℝ) • conj (nu y) - c1)
      rw [show (1 / 6 : ℝ) • conj (nu y) - (c2 + (1 / 6 : ℝ) • conj (nu y) - c1) = c1 - c2 by ring] at this
      linarith
    rw [norm_c12, h6] at h1
    linarith
  rw [cP, Fh_hole hy, hf, Fo_near]
  have := norm_add_le c2 ((1 / 6 : ℝ) • conj (nu y))
  rw [norm_c2, h6] at this
  linarith

lemma cA_hole1 : cA (c1 + (1 / 6 : ℝ) • tauc y) = (1 / 4 : ℝ) • conj (nu y) := by
  have h6 := norm_conj_nu hy
  have hn : ‖c1 + (1 / 6 : ℝ) • conj (nu y)‖ ≤ 1 / 2 := by
    have := norm_add_le c1 ((1 / 6 : ℝ) • conj (nu y))
    rw [norm_c1, h6] at this
    linarith
  rw [cA, Fh_hole hy, Fo_near (by linarith), Esl_near hn]
  have e : c1 + (1 / 6 : ℝ) • conj (nu y) + ((1 / 3 : ℝ) : ℂ) = (1 / 6 : ℝ) • conj (nu y) := by
    rw [c1]; push_cast; ring
  rw [e, FS_bdry h6, smul_smul]
  norm_num

end

end Cap

end

noncomputable section
open Set Topology ModularFunctor Geometry Geometry.SimplicialComplex ComplexConjugate

namespace Cap

theorem isCertP : IsCert TP posP certPU certPV := by decide +kernel

theorem isCertA : IsCert TA posP certAU certAV := by decide +kernel

theorem isCertW : IsCert TW posW certWU certWV := by decide +kernel

theorem isCertD : IsCert TD posD [] [] := by decide +kernel

abbrev SD : ExtendedSurface := mkSurf TD posD circD innD surfOK_D manD sgnD ⟨_, _, isCertD⟩
abbrev SP : ExtendedSurface := mkSurf TP posP circP innP surfOK_P manP sgnP ⟨_, _, isCertP⟩
abbrev SA : ExtendedSurface := mkSurf TA posP circA innA surfOK_A manA sgnA ⟨_, _, isCertA⟩
abbrev SW : ExtendedSurface := mkSurf TW posW circW innW surfOK_W manW sgnW ⟨_, _, isCertW⟩

lemma smul_conj (a : ℝ) (w : ℂ) : ((a : ℝ) : ℂ) * conj w = a • conj w := by
  rw [Complex.real_smul]

abbrev stdD : StandardSurface 1 where
  toExtendedSurface := SD
  circle := circleEquiv
  circle_vertex := circle_vertex'
  circle_reflect := circle_reflect'
  chart := chartD
  numbering := Equiv.refl _
  chart_param := fun j t => by
    show cD (lam posD (Pm (circD j) t)) = modelParam 1 j (circleEquiv t)
    fin_cases j
    show cD (lam posD (Pm ![0,1,2] t)) = modelParam 1 0 (circleEquiv t)
    rw [lam_outer_D t.2, cD_outer t.2, circleEquiv_coe]
    simp [modelParam]
  form_eq_zero := rfl

abbrev stdP : StandardSurface 3 where
  toExtendedSurface := SP
  circle := circleEquiv
  circle_vertex := circle_vertex'
  circle_reflect := circle_reflect'
  chart := chartP
  numbering := Equiv.refl _
  chart_param := fun j t => by
    show cP (lam posP (Pm (circP j) t)) = modelParam 3 j (circleEquiv t)
    fin_cases j
    · show cP (lam posP (Pm ![0,1,2] t)) = modelParam 3 0 (circleEquiv t)
      rw [lam_outer_P t.2, cP_outer t.2, circleEquiv_coe]
      simp [modelParam]
    · show cP (lam posP (Pm ![3,5,4] t)) = modelParam 3 1 (circleEquiv t)
      rw [lam_hole1 t.2, cP_hole1 t.2, circleEquiv_coe]
      simp only [modelParam, modelCentre, modelRadius, Fin.val_one, one_ne_zero, if_false]
      rw [smul_conj, c1]
      norm_num
    · show cP (lam posP (Pm ![6,8,7] t)) = modelParam 3 2 (circleEquiv t)
      rw [lam_hole2 t.2, cP_hole2 t.2, circleEquiv_coe]
      simp only [modelParam, modelCentre, modelRadius, Fin.val_two, OfNat.ofNat_ne_zero, if_false]
      rw [smul_conj, c2]
      norm_num
  form_eq_zero := rfl

abbrev stdA : StandardSurface 2 where
  toExtendedSurface := SA
  circle := circleEquiv
  circle_vertex := circle_vertex'
  circle_reflect := circle_reflect'
  chart := chartA
  numbering := Equiv.refl _
  chart_param := fun j t => by
    show cA (lam posP (Pm (circA j) t)) = modelParam 2 j (circleEquiv t)
    fin_cases j
    · show cA (lam posP (Pm ![0,1,2] t)) = modelParam 2 0 (circleEquiv t)
      rw [lam_outer_P t.2, cA_outer t.2, circleEquiv_coe]
      simp [modelParam]
    · show cA (lam posP (Pm ![3,5,4] t)) = modelParam 2 1 (circleEquiv t)
      rw [lam_hole1 t.2, cA_hole1 t.2, circleEquiv_coe]
      simp only [modelParam, modelCentre, modelRadius, Fin.val_one, one_ne_zero, if_false]
      rw [smul_conj]
      norm_num
  form_eq_zero := rfl

end Cap

end

noncomputable section
open Set Topology ModularFunctor Geometry Geometry.SimplicialComplex

namespace Cap

def pushL {M N : ℕ} (f : Fin M → Fin N) : E M →ₗ[ℝ] E N :=
  ∑ i, (coordL i).smulRight (bv (f i))

def pullL {M N : ℕ} (f : Fin M → Fin N) : E N →ₗ[ℝ] E M :=
  ∑ i, (coordL (f i)).smulRight (bv i)

lemma pushL_apply {M N : ℕ} (f : Fin M → Fin N) (x : E M) : pushL f x = ∑ i, x i • bv (f i) := by
  simp [pushL, LinearMap.sum_apply]

lemma pullL_apply {M N : ℕ} (f : Fin M → Fin N) (x : E N) (i : Fin M) : (pullL f x) i = x (f i) := by
  simp [pullL, LinearMap.sum_apply, bv_apply]

lemma pushL_bv {M N : ℕ} (f : Fin M → Fin N) (i : Fin M) : pushL f (bv i) = bv (f i) := by
  rw [pushL_apply]
  rw [Finset.sum_eq_single i]
  · simp [bv_apply]
  · intro j _ hj; simp [bv_apply, hj]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma pushL_coord {M N : ℕ} (f : Fin M → Fin N) (x : E M) (j : Fin N) :
    (pushL f x) j = ∑ i, if f i = j then x i else 0 := by
  rw [pushL_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, bv_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f i = j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

lemma pushL_comp {M N K : ℕ} (f : Fin M → Fin N) (g : Fin N → Fin K) (x : E M) :
    pushL g (pushL f x) = pushL (g ∘ f) x := by
  rw [pushL_apply f, map_sum, pushL_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, pushL_bv]; rfl

lemma pushL_id {M : ℕ} (x : E M) : pushL (id : Fin M → Fin M) x = x := by
  rw [pushL_apply]; exact (sum_bv x).symm

lemma pull_push {M N : ℕ} (f : Fin M → Fin N) (hf : Function.Injective f) (x : E M) :
    pullL f (pushL f x) = x := by
  ext i
  rw [pullL_apply, pushL_coord]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; rw [if_neg (fun h => hj (hf h))]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma pushL_inj {M N : ℕ} (f : Fin M → Fin N) (hf : Function.Injective f) :
    Function.Injective (pushL f) := fun x y h => by
  rw [← pull_push f hf x, ← pull_push f hf y, h]

lemma pushL_Pm {M N : ℕ} (f : Fin M → Fin N) (p : Fin 3 → Fin M) (y : Fin 3 →₀ ℝ) :
    pushL f (Pm p y) = Pm (f ∘ p) y := by
  simp only [Pm_apply, map_add, map_smul, pushL_bv, Function.comp_apply]

lemma pushL_hull {M N : ℕ} (f : Fin M → Fin N) (σ : Finset (Fin M)) (x : E M)
    (hx : x ∈ hullSet σ) : pushL f x ∈ hullSet (σ.image f) := by
  refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
  · rw [pushL_coord]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hx.1 i; exact le_rfl]
  · simp only [pushL_coord]
    rw [Finset.sum_comm]
    simp [hx.2.1]
  · rw [pushL_coord]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : f i = j
    · rw [if_pos h]
      apply hx.2.2
      intro hi
      exact hj (Finset.mem_image.2 ⟨i, hi, h⟩)
    · rw [if_neg h]

lemma push_pull {M N : ℕ} (f : Fin M → Fin N) (hf : Function.Injective f) (σ : Finset (Fin M))
    (x : E N) (hx : x ∈ hullSet (σ.image f)) :
    pullL f x ∈ hullSet σ ∧ pushL f (pullL f x) = x := by
  have hoff : ∀ j, (∀ i, f i ≠ j) → x j = 0 := fun j hj =>
    hx.2.2 j (fun h => by obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h; exact hj i hi)
  have e : pushL f (pullL f x) = x := by
    ext j
    rw [pushL_coord]
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [Finset.sum_eq_single i]
      · simp [pullL_apply]
      · intro k _ hk; rw [if_neg (fun h => hk (hf h))]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [hoff j (fun i hi => hj ⟨i, hi⟩)]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg (fun h => hj ⟨i, h⟩)]
  refine ⟨⟨fun i => by rw [pullL_apply]; exact hx.1 _, ?_, fun i hi => ?_⟩, e⟩
  · have := hx.2.1
    rw [← e] at this
    simp only [pushL_coord] at this
    rw [Finset.sum_comm] at this
    simpa using this
  · rw [pullL_apply]
    apply hx.2.2
    intro h
    obtain ⟨k, hk, hki⟩ := Finset.mem_image.1 h
    exact hi (hf hki ▸ hk)

lemma tri_image {M N : ℕ} (f : Fin M → Fin N) (t : Fin M × Fin M × Fin M) :
    (tri t).image f = tri (f t.1, f t.2.1, f t.2.2) := by
  simp [tri, Finset.image_insert]

end Cap

end

noncomputable section
open Set Topology ModularFunctor Geometry Geometry.SimplicialComplex

namespace Cap

def j1 : Fin 9 → Fin 12 := fun i => Fin.castAdd 3 i
def j2 : Fin 3 → Fin 12 := fun i => Fin.natAdd 9 i
def qf : Fin 12 → Fin 9 := ![0,1,2,3,4,5,6,7,8,6,7,8]
def kap : Fin 3 → Fin 9 := ![6,7,8]

lemma j1_inj : Function.Injective j1 := by decide
lemma j2_inj : Function.Injective j2 := by decide
lemma kap_inj : Function.Injective kap := by decide
lemma qf_j1 : qf ∘ j1 = id := by decide
lemma qf_j2 : qf ∘ j2 = kap := by decide

/-- simplicial maps between canonical spaces -/
lemma push_mem {M N : ℕ} (f : Fin M → Fin N) (TL₁ : List (Fin M × Fin M × Fin M))
    (TL₂ : List (Fin N × Fin N × Fin N)) (h : ∀ t ∈ TL₁, (f t.1, f t.2.1, f t.2.2) ∈ TL₂)
    (x : E M) (hx : x ∈ (canon (TL₁.map tri)).space) : pushL f x ∈ (canon (TL₂.map tri)).space := by
  rw [mem_canon_space] at hx ⊢
  obtain ⟨σ, hσ, hx⟩ := hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hσ
  exact ⟨_, List.mem_map_of_mem (h t ht), by rw [← tri_image]; exact pushL_hull f _ x hx⟩

def pushC {M N : ℕ} (f : Fin M → Fin N) (TL₁ : List (Fin M × Fin M × Fin M))
    (TL₂ : List (Fin N × Fin N × Fin N)) (h : ∀ t ∈ TL₁, (f t.1, f t.2.1, f t.2.2) ∈ TL₂) :
    C((canon (TL₁.map tri)).space, (canon (TL₂.map tri)).space) :=
  ⟨fun x => ⟨pushL f x, push_mem f TL₁ TL₂ h x x.2⟩,
    ((LinearMap.continuous_of_finiteDimensional (pushL f)).comp continuous_subtype_val).subtype_mk _⟩

lemma mem_tri_iff {N : ℕ} (i : Fin N) (t : Fin N × Fin N × Fin N) : i ∈ tri t ↔ mem3 i t = true := by
  simp [tri, mem3, or_assoc]

lemma hJ1 : ∀ t ∈ TP, (j1 t.1, j1 t.2.1, j1 t.2.2) ∈ TW := by
  have h : (TP.all fun t => TW.contains (j1 t.1, j1 t.2.1, j1 t.2.2)) = true := by decide
  intro t ht
  simpa using List.all_eq_true.1 h t ht
lemma hJ2 : ∀ t ∈ TD, (j2 t.1, j2 t.2.1, j2 t.2.2) ∈ TW := by
  have h : (TD.all fun t => TW.contains (j2 t.1, j2 t.2.1, j2 t.2.2)) = true := by decide
  intro t ht
  simpa using List.all_eq_true.1 h t ht
lemma hQ : ∀ t ∈ TW, (qf t.1, qf t.2.1, qf t.2.2) ∈ TA := by
  have h : (TW.all fun t => TA.contains (qf t.1, qf t.2.1, qf t.2.2)) = true := by decide
  intro t ht
  simpa using List.all_eq_true.1 h t ht
lemma hK : ∀ t ∈ TD, (kap t.1, kap t.2.1, kap t.2.2) ∈ TA := by
  have h : (TD.all fun t => TA.contains (kap t.1, kap t.2.1, kap t.2.2)) = true := by decide
  intro t ht
  simpa using List.all_eq_true.1 h t ht
lemma hI : ∀ t ∈ TP, ((id : Fin 9 → Fin 9) t.1, (id : Fin 9 → Fin 9) t.2.1, (id : Fin 9 → Fin 9) t.2.2) ∈ TA :=
  fun _ ht => List.mem_cons_of_mem _ ht
lemma hWsplit : ∀ t ∈ TW, (∃ t' ∈ TP, t = (j1 t'.1, j1 t'.2.1, j1 t'.2.2)) ∨
    (∃ t' ∈ TD, t = (j2 t'.1, j2 t'.2.1, j2 t'.2.2)) := by
  have h : (TW.all fun t => (TP.any fun t' => t == (j1 t'.1, j1 t'.2.1, j1 t'.2.2)) ||
      (TD.any fun t' => t == (j2 t'.1, j2 t'.2.1, j2 t'.2.2))) = true := by decide
  intro t ht
  have := List.all_eq_true.1 h t ht
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at this
  exact this
lemma hb678 : ∀ t ∈ TP, (6 : Fin 9) ∉ tri t ∨ (7 : Fin 9) ∉ tri t ∨ (8 : Fin 9) ∉ tri t := by
  have h : (TP.all fun t => !(mem3 6 t) || !(mem3 7 t) || !(mem3 8 t)) = true := by decide
  intro t ht
  have := List.all_eq_true.1 h t ht
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  rw [mem_tri_iff, mem_tri_iff, mem_tri_iff]
  rcases this with (h1 | h1) | h1
  · exact Or.inl (by rw [h1]; exact Bool.false_ne_true)
  · exact Or.inr (Or.inl (by rw [h1]; exact Bool.false_ne_true))
  · exact Or.inr (Or.inr (by rw [h1]; exact Bool.false_ne_true))

abbrev XP : Type := (canon (TP.map tri)).space
abbrev XD : Type := (canon (TD.map tri)).space
abbrev XW : Type := (canon (TW.map tri)).space
abbrev XA : Type := (canon (TA.map tri)).space

def J1c : C(XP, XW) := pushC j1 TP TW hJ1
def J2c : C(XD, XW) := pushC j2 TD TW hJ2
def Qc : C(XW, XA) := pushC qf TW TA hQ
def Kc : C(XD, XA) := pushC kap TD TA hK
def Ic : C(XP, XA) := pushC id TP TA hI

instance : CompactSpace SP.carrier := canon_compact _
instance : CompactSpace SD.carrier := canon_compact _
instance : CompactSpace SW.carrier := canon_compact _
instance : CompactSpace SA.carrier := canon_compact _

lemma J1c_coe (x : XP) : ((J1c x : XW) : E 12) = pushL j1 (x : E 9) := rfl
lemma J2c_coe (x : XD) : ((J2c x : XW) : E 12) = pushL j2 (x : E 3) := rfl
lemma Qc_coe (x : XW) : ((Qc x : XA) : E 9) = pushL qf (x : E 12) := rfl
lemma Kc_coe (x : XD) : ((Kc x : XA) : E 9) = pushL kap (x : E 3) := rfl
lemma Ic_coe (x : XP) : ((Ic x : XA) : E 9) = (x : E 9) := pushL_id _

lemma Qc_J1c (x : XP) : Qc (J1c x) = Ic x := by
  apply Subtype.ext
  rw [Qc_coe, J1c_coe, Ic_coe, pushL_comp, qf_j1, pushL_id]

lemma Qc_J2c (x : XD) : Qc (J2c x) = Kc x := by
  apply Subtype.ext
  rw [Qc_coe, J2c_coe, Kc_coe, pushL_comp, qf_j2]

lemma J1c_inj : Function.Injective J1c := fun _ _ h =>
  Subtype.ext (pushL_inj j1 j1_inj (congrArg Subtype.val h))
lemma J2c_inj : Function.Injective J2c := fun _ _ h =>
  Subtype.ext (pushL_inj j2 j2_inj (congrArg Subtype.val h))
lemma Kc_inj : Function.Injective Kc := fun _ _ h =>
  Subtype.ext (pushL_inj kap kap_inj (congrArg Subtype.val h))
lemma Ic_inj : Function.Injective Ic := fun x y h =>
  Subtype.ext (by have := congrArg Subtype.val h; rwa [Ic_coe, Ic_coe] at this)

lemma SW_cases (w : XW) : (∃ x : XP, J1c x = w) ∨ (∃ d : XD, J2c d = w) := by
  obtain ⟨σ, hσ, hw⟩ := (mem_canon_space _ _).1 w.2
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hσ
  rcases hWsplit t ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
  · rw [← tri_image] at hw
    obtain ⟨h1, h2⟩ := push_pull j1 j1_inj _ _ hw
    exact Or.inl ⟨⟨pullL j1 w, (mem_canon_space _ _).2 ⟨_, List.mem_map_of_mem ht', h1⟩⟩,
      Subtype.ext h2⟩
  · rw [← tri_image] at hw
    obtain ⟨h1, h2⟩ := push_pull j2 j2_inj _ _ hw
    exact Or.inr ⟨⟨pullL j2 w, (mem_canon_space _ _).2 ⟨_, List.mem_map_of_mem ht', h1⟩⟩,
      Subtype.ext h2⟩

lemma J1_ne_J2 (x : XP) (d : XD) : J1c x ≠ J2c d := by
  intro h
  have h' : pushL j1 (x : E 9) = pushL j2 (d : E 3) := congrArg Subtype.val h
  obtain ⟨σ, -, hx⟩ := (mem_canon_space _ _).1 x.2
  have hx1 := hx.2.1
  have key : ∀ (k : Fin 3) (i : Fin 9), j2 k ≠ j1 i := by decide
  have : ∀ i : Fin 9, (x : E 9) i = 0 := by
    intro i
    have e := congrFun (congrArg (fun v : E 12 => (v : Fin 12 → ℝ)) h') (j1 i)
    simp only at e
    rw [← pullL_apply j1, pull_push j1 j1_inj, pushL_coord] at e
    rw [e]
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg (key k i)]
  simp [this] at hx1

def splitEquiv : XP ⊕ XD ≃ XW :=
  Equiv.ofBijective (Sum.elim J1c J2c) ⟨by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (J1c_inj h)
    · exact absurd h (J1_ne_J2 x y)
    · exact absurd h.symm (J1_ne_J2 y x)
    · exact congrArg Sum.inr (J2c_inj h), by
    intro w
    rcases SW_cases w with ⟨x, rfl⟩ | ⟨d, rfl⟩
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr d, rfl⟩⟩

def splitH : XW ≃ₜ XP ⊕ XD :=
  (Continuous.homeoOfEquivCompactToT2 (f := splitEquiv)
    (J1c.continuous.sumElim J2c.continuous)).symm

lemma splitH_symm_inl (x : XP) : splitH.symm (Sum.inl x) = J1c x := rfl
lemma splitH_symm_inr (x : XD) : splitH.symm (Sum.inr x) = J2c x := rfl
lemma splitH_J1 (x : XP) : splitH (J1c x) = Sum.inl x := by
  rw [← splitH_symm_inl, Homeomorph.apply_symm_apply]
lemma splitH_J2 (x : XD) : splitH (J2c x) = Sum.inr x := by
  rw [← splitH_symm_inr, Homeomorph.apply_symm_apply]

end Cap

end

noncomputable section
open Set Topology ModularFunctor Geometry Geometry.SimplicialComplex

namespace Cap

abbrev tauW : Equiv.Perm (Fin 3 ⊕ Fin 1) :=
  @Equiv.swap (Fin 3 ⊕ Fin 1) (fun a b => Classical.propDecidable (a = b)) (Sum.inl 2) (Sum.inr 0)

lemma tauW_l : tauW (Sum.inl 2) = Sum.inr 0 :=
  @Equiv.swap_apply_left _ (fun a b => Classical.propDecidable (a = b)) _ _
lemma tauW_r : tauW (Sum.inr 0) = Sum.inl 2 :=
  @Equiv.swap_apply_right _ (fun a b => Classical.propDecidable (a = b)) _ _
lemma tauW_cases (i : Fin 3 ⊕ Fin 1) (h : tauW i ≠ i) : i = Sum.inl 2 ∨ i = Sum.inr 0 := by
  by_contra hc
  rw [not_or] at hc
  exact h (@Equiv.swap_apply_of_ne_of_ne _ (fun a b => Classical.propDecidable (a = b)) _ _ _ hc.1 hc.2)

lemma SW_param_coe (i : Fin 3 ⊕ Fin 1) (s : stdPLCircle) :
    ((SW.param i s : XW) : E 12) = Pm (circW i) s := rfl
lemma SP_param_coe (i : Fin 3) (s : stdPLCircle) : ((SP.param i s : XP) : E 9) = Pm (circP i) s := rfl
lemma SA_param_coe (i : Fin 2) (s : stdPLCircle) : ((SA.param i s : XA) : E 9) = Pm (circA i) s := rfl
lemma SD_param_coe (i : Fin 1) (s : stdPLCircle) : ((SD.param i s : XD) : E 3) = Pm (circD i) s := rfl

lemma swap12_0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
lemma swap12_1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
lemma swap12_2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide

lemma Pm_swap {N : ℕ} (p : Fin 3 → Fin N) (s : Fin 3 →₀ ℝ) :
    Pm p (Finsupp.equivMapDomain (Equiv.swap 1 2) s) = Pm (p ∘ Equiv.swap 1 2) s := by
  simp only [Pm_apply, Finsupp.equivMapDomain_apply, Equiv.symm_swap, Function.comp_apply,
    swap12_0, swap12_1, swap12_2]
  abel

lemma circW_swap (i : Fin 3 ⊕ Fin 1) (h : tauW i ≠ i) :
    qf ∘ circW i = qf ∘ circW (tauW i) ∘ Equiv.swap 1 2 := by
  rcases tauW_cases i h with rfl | rfl
  · rw [tauW_l]; decide
  · rw [tauW_r]; decide

lemma Qc_rel (w w' : XW) (h : SW.GluingRel tauW w w') : Qc w = Qc w' := by
  obtain ⟨i, hi, s, t, hst, rfl, rfl⟩ := h
  apply Subtype.ext
  rw [Qc_coe, Qc_coe, SW_param_coe, SW_param_coe, hst, Pm_swap, pushL_Pm, pushL_Pm, circW_swap i hi.1]

lemma XA_cases (x : XA) : (∃ y : XP, Ic y = x) ∨ (∃ d : XD, Kc d = x) := by
  obtain ⟨σ, hσ, hx⟩ := (mem_canon_space _ _).1 x.2
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hσ
  rcases List.mem_cons.1 ht with rfl | ht
  · have e : tri ((6 : Fin 9), (7 : Fin 9), (8 : Fin 9)) = (tri ((0 : Fin 3), (1 : Fin 3), (2 : Fin 3))).image kap := by
      rw [tri_image]; rfl
    rw [e] at hx
    obtain ⟨h1, h2⟩ := push_pull kap kap_inj _ _ hx
    exact Or.inr ⟨⟨pullL kap x, (mem_canon_space _ _).2 ⟨_, List.mem_map_of_mem (by simp [TD]), h1⟩⟩,
      Subtype.ext h2⟩
  · exact Or.inl ⟨⟨x, (mem_canon_space _ _).2 ⟨_, List.mem_map_of_mem ht, hx⟩⟩,
      Subtype.ext (Ic_coe _)⟩

lemma Qc_surj : Function.Surjective Qc := by
  intro x
  rcases XA_cases x with ⟨y, rfl⟩ | ⟨d, rfl⟩
  · exact ⟨J1c y, Qc_J1c y⟩
  · exact ⟨J2c d, Qc_J2c d⟩

lemma glue_rel (x : XP) (d : XD) (h : Ic x = Kc d) : SW.GluingRel tauW (J1c x) (J2c d) := by
  have hx : (x : E 9) = pushL kap (d : E 3) := by
    have := congrArg Subtype.val h
    rwa [Ic_coe, Kc_coe] at this
  obtain ⟨σ, hσ, hd⟩ := (mem_canon_space _ _).1 d.2
  have hd0 := hd.1
  have hd1 := hd.2.1
  rw [Fin.sum_univ_three] at hd1
  obtain ⟨σ', hσ', hx'⟩ := (mem_canon_space _ _).1 x.2
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hσ'
  have hc : ∀ k : Fin 3, (x : E 9) (kap k) = (d : E 3) k := by
    intro k
    rw [hx, ← pullL_apply kap, pull_push kap kap_inj]
  set s : Fin 3 →₀ ℝ := (d : E 3) 0 • fs 0 + (d : E 3) 2 • fs 1 + (d : E 3) 1 • fs 2 with hs
  have s0 : s 0 = (d : E 3) 0 := by simp [hs, fs]
  have s1 : s 1 = (d : E 3) 2 := by simp [hs, fs]
  have s2 : s 2 = (d : E 3) 1 := by simp [hs, fs]
  have hsm : s ∈ (SimplicialComplex.stdSimplexBoundary 2).space := by
    rw [mem_stdBoundary2]
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · show 0 ≤ s 0; rw [s0]; exact hd0 0
      · show 0 ≤ s 1; rw [s1]; exact hd0 2
      · show 0 ≤ s 2; rw [s2]; exact hd0 1
    · rw [Fin.sum_univ_three, s0, s1, s2]; linarith
    · rcases hb678 t ht with h6 | h7 | h8
      · exact ⟨0, by rw [s0, ← hc 0]; exact hx'.2.2 _ h6⟩
      · exact ⟨2, by rw [s2, ← hc 1]; exact hx'.2.2 _ h7⟩
      · exact ⟨1, by rw [s1, ← hc 2]; exact hx'.2.2 _ h8⟩
  refine ⟨Sum.inl 2, ⟨by rw [tauW_l]; simp, by rw [tauW_l, tauW_r]⟩, ⟨s, hsm⟩, stdPLCircle.reflect ⟨s, hsm⟩,
    stdPLCircle.reflectLinear_apply _, ?_, ?_⟩
  · apply Subtype.ext
    rw [J1c_coe, SW_param_coe, hx, pushL_comp, pushL_apply, Fin.sum_univ_three, Pm_apply, s0, s1, s2]
    show _ = (d : E 3) 0 • bv 6 + (d : E 3) 2 • bv 8 + (d : E 3) 1 • bv 7
    have e0 : (j1 ∘ kap) 0 = 6 := by decide
    have e1 : (j1 ∘ kap) 1 = 7 := by decide
    have e2 : (j1 ∘ kap) 2 = 8 := by decide
    rw [e0, e1, e2]; abel
  · rw [tauW_l]
    apply Subtype.ext
    rw [J2c_coe, SW_param_coe]
    show _ = Pm (circW (Sum.inr 0)) (stdPLCircle.reflectLinear s)
    rw [stdPLCircle.reflectLinear_apply, Pm_swap, pushL_apply, Fin.sum_univ_three, Pm_apply, s0, s1, s2]
    have e0 : (circW (Sum.inr 0) ∘ ⇑(Equiv.swap (1 : Fin 3) 2)) 0 = j2 0 := by decide
    have e1 : (circW (Sum.inr 0) ∘ ⇑(Equiv.swap (1 : Fin 3) 2)) 1 = j2 2 := by decide
    have e2 : (circW (Sum.inr 0) ∘ ⇑(Equiv.swap (1 : Fin 3) 2)) 2 = j2 1 := by decide
    rw [e0, e1, e2]; abel

lemma Qc_eq (w w' : XW) (h : Qc w = Qc w') :
    (Quot.mk _ w : SW.GluedSpace tauW) = Quot.mk _ w' := by
  rcases SW_cases w with ⟨x, rfl⟩ | ⟨d, rfl⟩ <;> rcases SW_cases w' with ⟨x', rfl⟩ | ⟨d', rfl⟩
  · rw [Qc_J1c, Qc_J1c] at h; rw [Ic_inj h]
  · rw [Qc_J1c, Qc_J2c] at h; exact Quot.sound (glue_rel x d' h)
  · rw [Qc_J2c, Qc_J1c] at h; exact (Quot.sound (glue_rel x' d h.symm)).symm
  · rw [Qc_J2c, Qc_J2c] at h; rw [Kc_inj h]

def glueEquiv : SW.GluedSpace tauW ≃ XA :=
  Equiv.ofBijective (Quot.lift Qc Qc_rel) ⟨by
    intro a b h
    induction a using Quot.ind with | _ w => ?_
    induction b using Quot.ind with | _ w' => ?_
    exact Qc_eq w w' h, fun x => by
    obtain ⟨w, rfl⟩ := Qc_surj x
    exact ⟨Quot.mk _ w, rfl⟩⟩

def gluH : XA ≃ₜ SW.GluedSpace tauW :=
  (Continuous.homeoOfEquivCompactToT2 (f := glueEquiv)
    (continuous_quot_lift _ Qc.continuous)).symm

lemma gluH_symm_mk (w : XW) : gluH.symm (SW.gluingMap tauW w) = Qc w := rfl
lemma gluH_Qc (w : XW) : gluH (Qc w) = SW.gluingMap tauW w := by
  rw [← gluH_symm_mk, Homeomorph.apply_symm_apply]

end Cap

end

noncomputable section
open CategoryTheory AlgebraicTopology Simplicial Opposite

namespace Cap

abbrev Rm : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ

lemma chain_identity (S : SSet.{0}) (a b c : S ⟶ S)
    (h : ∀ (n : ℕ) (σ : S _⦋n⦌),
      ((ConcreteCategory.hom (a.app (op ⦋n⦌))) σ = σ ∧
        (ConcreteCategory.hom (b.app (op ⦋n⦌))) σ = (ConcreteCategory.hom (c.app (op ⦋n⦌))) σ) ∨
      ((ConcreteCategory.hom (a.app (op ⦋n⦌))) σ = (ConcreteCategory.hom (c.app (op ⦋n⦌))) σ ∧
        (ConcreteCategory.hom (b.app (op ⦋n⦌))) σ = σ)) :
    SSet.chainComplexMap a Rm + SSet.chainComplexMap b Rm = 𝟙 _ + SSet.chainComplexMap c Rm := by
  ext n : 1
  apply SSet.chainComplex_hom_ext
  intro σ
  simp only [HomologicalComplex.add_f_apply, HomologicalComplex.id_f, Preadditive.comp_add,
    SSet.ι_chainComplexMap_f, Category.comp_id]
  rcases h n σ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def piX (x₀ : X) : C(X ⊕ Y, X ⊕ Y) :=
  ⟨Sum.elim Sum.inl (fun _ => Sum.inl x₀), continuous_inl.sumElim continuous_const⟩
def piY (y₀ : Y) : C(X ⊕ Y, X ⊕ Y) :=
  ⟨Sum.elim (fun _ => Sum.inr y₀) Sum.inr, continuous_const.sumElim continuous_inr⟩
def kapXY (x₀ : X) (y₀ : Y) : C(X ⊕ Y, X ⊕ Y) :=
  ⟨Sum.elim (fun _ => Sum.inr y₀) (fun _ => Sum.inl x₀), continuous_const.sumElim continuous_const⟩
def rhoX (x₀ : X) : C(X ⊕ Y, X) := ⟨Sum.elim id (fun _ => x₀), continuous_id.sumElim continuous_const⟩
def rhoY (y₀ : Y) : C(X ⊕ Y, Y) := ⟨Sum.elim (fun _ => y₀) id, continuous_const.sumElim continuous_id⟩
def kB : C(X ⊕ Y, Bool) := ⟨Sum.elim (fun _ => false) (fun _ => true), continuous_const.sumElim continuous_const⟩
def jB (x₀ : X) (y₀ : Y) : C(Bool, X ⊕ Y) := ⟨fun b => if b then Sum.inl x₀ else Sum.inr y₀, continuous_of_discreteTopology⟩

lemma simplex_dichotomy (n : ℕ) (g : C(SimplexCategory.toTop.{0}.obj ⦋n⦌, X ⊕ Y)) :
    (∀ p, ∃ x, g p = Sum.inl x) ∨ (∀ p, ∃ y, g p = Sum.inr y) := by
  have hc : IsConnected (Set.range g) := isConnected_range g.continuous
  rcases Sum.isConnected_iff.1 hc with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
  · left
    intro p
    have : g p ∈ Sum.inl '' t := ht ▸ Set.mem_range_self p
    obtain ⟨x, -, hx⟩ := this
    exact ⟨x, hx.symm⟩
  · right
    intro p
    have : g p ∈ Sum.inr '' t := ht ▸ Set.mem_range_self p
    obtain ⟨y, -, hy⟩ := this
    exact ⟨y, hy.symm⟩

lemma toSSet_map_eq (f : C(X ⊕ Y, X ⊕ Y)) (n : ℕ)
    (σ : (TopCat.toSSet.obj (TopCat.of (X ⊕ Y))) _⦋n⦌) (τ : (TopCat.toSSet.obj (TopCat.of (X ⊕ Y))) _⦋n⦌)
    (h : ∀ p, f (σ.down.hom p) = τ.down.hom p) :
    (ConcreteCategory.hom ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌))) σ = τ := by
  apply ULift.ext
  apply TopCat.hom_ext
  ext p
  exact h p

theorem chain_sum (x₀ : X) (y₀ : Y) :
    ((singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj Rm).map (TopCat.ofHom (piX (Y := Y) x₀)) +
      ((singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj Rm).map (TopCat.ofHom (piY (X := X) y₀)) =
    𝟙 _ + ((singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj Rm).map (TopCat.ofHom (kapXY x₀ y₀)) := by
  refine chain_identity (TopCat.toSSet.obj (TopCat.of (X ⊕ Y))) _ _ _ (fun n σ => ?_)
  rcases simplex_dichotomy n σ.down.hom with h | h
  · left
    constructor
    · apply toSSet_map_eq
      intro p
      obtain ⟨x, hx⟩ := h p
      rw [hx]; rfl
    · apply toSSet_map_eq
      intro p
      obtain ⟨x, hx⟩ := h p
      show piY y₀ (σ.down.hom p) = kapXY x₀ y₀ (σ.down.hom p)
      rw [hx]; rfl
  · right
    constructor
    · apply toSSet_map_eq
      intro p
      obtain ⟨x, hx⟩ := h p
      show piX x₀ (σ.down.hom p) = kapXY x₀ y₀ (σ.down.hom p)
      rw [hx]; rfl
    · apply toSSet_map_eq
      intro p
      obtain ⟨x, hx⟩ := h p
      rw [hx]; rfl

end Cap

end

noncomputable section
open CategoryTheory AlgebraicTopology Simplicial Opposite

namespace Cap

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem h1_surj_of_homotopy (f : C(X, Y)) (s : C(Y, X))
    (H : ContinuousMap.Homotopy (f.comp s) (ContinuousMap.id Y)) :
    Function.Surjective (realH1Map f) := by
  have h1 : realH1Map (f.comp s) = realH1Map (ContinuousMap.id Y) :=
    congrArg ModuleCat.Hom.hom
      (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (C := ModuleCat.{0} ℝ)
        (f := TopCat.ofHom (f.comp s)) (g := TopCat.ofHom (ContinuousMap.id Y)) H
        (ModuleCat.of ℝ ℝ) 1)
  rw [realH1Map_comp, realH1Map_id] at h1
  intro h
  exact ⟨realH1Map s h, by rw [← LinearMap.comp_apply, h1]; rfl⟩

lemma realH1Map_kB_zero : realH1Map (kB : C(X ⊕ Y, Bool)) = 0 := by
  have hz := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℝ) 1 Rm
    (TopCat.of Bool) one_ne_zero
  have : ((singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj Rm).map (TopCat.ofHom (kB : C(X ⊕ Y, Bool))) = 0 :=
    hz.eq_of_tgt _ _
  show (((singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj Rm).map (TopCat.ofHom kB)).hom = 0
  rw [this]; rfl

theorem h1_sum (x₀ : X) (y₀ : Y) :
    LinearMap.range (realH1Map (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y))) ⊔
      LinearMap.range (realH1Map (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y))) = ⊤ := by
  have key : realH1Map (piX (Y := Y) x₀) + realH1Map (piY (X := X) y₀) =
      LinearMap.id + realH1Map (kapXY x₀ y₀) := by
    have h2 := congrArg (fun φ => HomologicalComplex.homologyMap φ 1) (chain_sum x₀ y₀)
    simp only [HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_id] at h2
    have h3 := congrArg ModuleCat.Hom.hom h2
    simp only [ModuleCat.hom_add, ModuleCat.hom_id] at h3
    exact h3
  have hk : realH1Map (kapXY x₀ y₀) = 0 := by
    have e : kapXY x₀ y₀ = (jB x₀ y₀).comp kB := by
      ext p; rcases p with p | p <;> rfl
    rw [e, realH1Map_comp, realH1Map_kB_zero, LinearMap.comp_zero]
  rw [hk, add_zero] at key
  have eX : piX (Y := Y) x₀ = (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)).comp (rhoX x₀) := by
    ext p; rcases p with p | p <;> rfl
  have eY : piY (X := X) y₀ = (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)).comp (rhoY y₀) := by
    ext p; rcases p with p | p <;> rfl
  rw [eX, eY, realH1Map_comp, realH1Map_comp] at key
  rw [eq_top_iff]
  intro h _
  have := congrArg (fun φ : realH1 (X ⊕ Y) →ₗ[ℝ] realH1 (X ⊕ Y) => φ h) key
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at this
  rw [← this]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

end Cap

end

noncomputable section
open Set Topology ModularFunctor Geometry Geometry.SimplicialComplex

namespace Cap

instance : CompactSpace stdPLTriangle := isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (2 + 1)))

lemma subchart_isotopy {X : Type} [TopologicalSpace X] [T2Space X] (c' : C(stdPLTriangle, X))
    (hinj : Function.Injective c') (p : stdPLTriangle) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (c : C(stdPLTriangle, X))
    (hc : ∀ x y : stdPLTriangle, (y : Fin (2 + 1) → ℝ) = (1 - s) • (p : Fin (2 + 1) → ℝ) +
      s • (x : Fin (2 + 1) → ℝ) → c x = c' y) : IsotopicThroughEmbeddings c c' := by
  have hσ : ∀ t : unitInterval, 0 < s + (t : ℝ) * (1 - s) ∧ s + (t : ℝ) * (1 - s) ≤ 1 := by
    intro t
    have h0 := t.2.1; have h1 := t.2.2
    constructor
    · nlinarith
    · nlinarith
  let hom : unitInterval × stdPLTriangle → stdPLTriangle := fun tx =>
    ⟨(1 - (s + (tx.1 : ℝ) * (1 - s))) • (p : Fin (2 + 1) → ℝ) +
      (s + (tx.1 : ℝ) * (1 - s)) • (tx.2 : Fin (2 + 1) → ℝ),
      convex_stdSimplex ℝ (Fin (2 + 1)) p.2 tx.2.2 (by linarith [(hσ tx.1).2]) (hσ tx.1).1.le (by ring)⟩
  have hhom : Continuous hom := by
    apply Continuous.subtype_mk
    fun_prop
  refine ⟨⟨fun tx => c' (hom tx), c'.continuous.comp hhom⟩, fun t => ?_, fun x => ?_, fun x => ?_⟩
  · have hcont : Continuous fun x : stdPLTriangle => c' (hom (t, x)) :=
      c'.continuous.comp (hhom.comp (continuous_const.prodMk continuous_id))
    refine (hcont.isClosedEmbedding ?_).isEmbedding
    intro x x' h
    have h' := congrArg Subtype.val (hinj h)
    simp only [hom] at h'
    have h'' : (s + (t : ℝ) * (1 - s)) • (x : Fin (2 + 1) → ℝ) =
        (s + (t : ℝ) * (1 - s)) • (x' : Fin (2 + 1) → ℝ) := add_left_cancel h'
    exact Subtype.ext (smul_right_injective _ (hσ t).1.ne' h'')
  · show c' (hom (0, x)) = c x
    refine (hc x (hom (0, x)) ?_).symm
    show (1 - (s + ((0 : unitInterval) : ℝ) * (1 - s))) • (p : Fin (2 + 1) → ℝ) +
      (s + ((0 : unitInterval) : ℝ) * (1 - s)) • (x : Fin (2 + 1) → ℝ) = _
    rw [Set.Icc.coe_zero, zero_mul, add_zero]
  · show c' (hom (1, x)) = c' x
    congr 1
    apply Subtype.ext
    show (1 - (s + ((1 : unitInterval) : ℝ) * (1 - s))) • (p : Fin (2 + 1) → ℝ) +
      (s + ((1 : unitInterval) : ℝ) * (1 - s)) • (x : Fin (2 + 1) → ℝ) = _
    rw [Set.Icc.coe_one, one_mul, add_sub_cancel, sub_self, zero_smul, zero_add, one_smul]
    rfl

lemma posChart_inj {N : ℕ} (L : List (Finset (Fin N))) (pz : Fin N → ℤ × ℤ) (v : Fin 3 → E N)
    (hv : oFun L pz v = 1) (f : stdPLTriangle → E N)
    (hf : ∀ x : stdPLTriangle, f x = ∑ i, (x : Fin (2 + 1) → ℝ) i • v i) : Function.Injective f := by
  obtain ⟨p, rfl, hp⟩ := oFun_ne_zero (show oFun L pz v ≠ 0 by rw [hv]; norm_num)
  obtain ⟨h01, h02, h12, -⟩ := sgn_ne_zero (show sgn L pz p ≠ 0 by rw [hp, hv]; norm_num)
  have hpinj : Function.Injective p := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; simp_all)
  intro x y hxy
  rw [hf, hf] at hxy
  apply Subtype.ext
  funext k
  have := congrArg (fun w : E N => w (p k)) hxy
  simp only [Function.comp_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    bv_apply, smul_eq_mul, hpinj.eq_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at this
  exact this

section
variable {M N : ℕ} {ι₁ ι₂ : Type} {TL₁ : List (Fin M × Fin M × Fin M)} {pz₁ : Fin M → ℤ × ℤ}
  {circ₁ : ι₁ → Fin 3 → Fin M} {inn₁ : ι₁ → Fin 3 → Fin M} {h₁ : SurfOK TL₁ pz₁ circ₁ inn₁}
  {hM₁ : (canon (TL₁.map tri)).IsCombinatorialManifoldWithBoundary 2} {hok₁ : SgnOK (TL₁.map tri) pz₁}
  {TL₂ : List (Fin N × Fin N × Fin N)} {pz₂ : Fin N → ℤ × ℤ}
  {circ₂ : ι₂ → Fin 3 → Fin N} {inn₂ : ι₂ → Fin 3 → Fin N} {h₂ : SurfOK TL₂ pz₂ circ₂ inn₂}
  {hM₂ : (canon (TL₂.map tri)).IsCombinatorialManifoldWithBoundary 2} {hok₂ : SgnOK (TL₂.map tri) pz₂}
  {hc₁ : ∃ U V, IsCert TL₁ pz₁ U V} {hc₂ : ∃ U V, IsCert TL₂ pz₂ U V}

lemma posChart_push (f : Fin M → Fin N) (hmem : ∀ t ∈ TL₁, (f t.1, f t.2.1, f t.2.2) ∈ TL₂)
    (hsg : ∀ i j k, sgnB TL₁ pz₁ i j k = 1 → sgnB TL₂ pz₂ (f i) (f j) (f k) = 1)
    (c : C(stdPLTriangle, (mkSurf TL₁ pz₁ circ₁ inn₁ h₁ hM₁ hok₁ hc₁).carrier))
    (hc : (mkSurf TL₁ pz₁ circ₁ inn₁ h₁ hM₁ hok₁ hc₁).IsPositiveChart c) :
    (mkSurf TL₂ pz₂ circ₂ inn₂ h₂ hM₂ hok₂ hc₂).IsPositiveChart ((pushC f TL₁ TL₂ hmem).comp c) := by
  obtain ⟨v, hv, hx⟩ := hc
  obtain ⟨p, rfl, hp⟩ := oFun_ne_zero (show oFun (TL₁.map tri) pz₁ v ≠ 0 by
    rw [show oFun (TL₁.map tri) pz₁ v = 1 from hv]; norm_num)
  refine ⟨bv ∘ (f ∘ p), ?_, fun x => ?_⟩
  · show oFun (TL₂.map tri) pz₂ (bv ∘ (f ∘ p)) = 1
    rw [oFun_bv]
    have h1 : sgn (TL₁.map tri) pz₁ p = 1 := hp.trans hv
    unfold sgn at h1 ⊢
    rw [sgn3_eq_sgnB] at h1 ⊢
    exact hsg _ _ _ h1
  · have := hx x
    show pushL f ((c x : (canon (TL₁.map tri)).space) : E M) = _
    have hx' : ((c x : (canon (TL₁.map tri)).space) : E M) =
        ∑ i, (x : Fin (2 + 1) → ℝ) i • (bv ∘ p) i := hx x
    rw [hx', map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    simp only [Function.comp_apply, pushL_bv]

lemma orientPres_push (f : Fin M → Fin N) (hmem : ∀ t ∈ TL₁, (f t.1, f t.2.1, f t.2.2) ∈ TL₂)
    (hsg : ∀ i j k, sgnB TL₁ pz₁ i j k = 1 → sgnB TL₂ pz₂ (f i) (f j) (f k) = 1) :
    ExtendedSurface.IsOrientationPreserving (mkSurf TL₁ pz₁ circ₁ inn₁ h₁ hM₁ hok₁ hc₁)
      (mkSurf TL₂ pz₂ circ₂ inn₂ h₂ hM₂ hok₂ hc₂) (pushC f TL₁ TL₂ hmem) := by
  unfold ExtendedSurface.IsOrientationPreserving
  exact fun c hc => ⟨_, posChart_push f hmem hsg c hc, .refl⟩

end

end Cap

end

noncomputable section
open Set Topology ModularFunctor ComplexConjugate Real

namespace Cap

def mParam (n : ℕ) (δ : ℝ) (j : Fin n) (w : ℂ) : ℂ :=
  if (j : ℕ) = 0 then ((1 - δ : ℝ) : ℂ) * w
  else modelCentre n j + ((modelRadius n + δ : ℝ) : ℂ) * conj w

def seamOff (n : ℕ) (δ : ℝ) (j : Fin n) (t : ℝ) : ℂ :=
  if t ≤ 1 / 3 then
    mParam n (3 * t * δ) j (Circle.exp (π / 2 + 3 * t * ((if (j : ℕ) = 0 then π else 0) - π / 2)))
  else if t ≤ 2 / 3 then
    mParam n δ j (Circle.exp (if (j : ℕ) = 0 then π else 0)) + ((3 * t - 1 : ℝ) : ℂ) *
      (mParam n δ (finRotate n j) (Circle.exp (if (finRotate n j : ℕ) = 0 then 0 else -π)) -
        mParam n δ j (Circle.exp (if (j : ℕ) = 0 then π else 0)))
  else
    mParam n ((3 - 3 * t) * δ) (finRotate n j)
      (Circle.exp ((if (finRotate n j : ℕ) = 0 then 0 else -π) +
        (3 * t - 2) * (-(π / 2) - (if (finRotate n j : ℕ) = 0 then 0 else -π))))

lemma mParam_zero (n : ℕ) (j : Fin n) (w : ℂ) : mParam n 0 j w = modelParam n j w := by
  simp [mParam, modelParam]

lemma seamOff_zero (n : ℕ) (j : Fin n) (t : ℝ) : seamOff n 0 j t = modelSeam n (π / 2) j t := by
  simp only [seamOff, modelSeam, mul_zero, mParam_zero]

lemma mParam_cont (n : ℕ) (j : Fin n) : Continuous fun p : ℝ × ℂ => mParam n p.1 j p.2 := by
  unfold mParam
  split_ifs
  · fun_prop
  · exact continuous_const.add ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      (Complex.continuous_conj.comp continuous_snd))

lemma seamOff_cont (n : ℕ) (j : Fin n) : Continuous fun p : ℝ × ℝ => seamOff n p.1 j p.2 := by
  have hexp : ∀ f : ℝ × ℝ → ℝ, Continuous f → Continuous fun p => ((Circle.exp (f p) : Circle) : ℂ) :=
    fun f hf => continuous_subtype_val.comp (Circle.exp.continuous.comp hf)
  have hm : ∀ (j' : Fin n) (d : ℝ × ℝ → ℝ) (w : ℝ × ℝ → ℂ), Continuous d → Continuous w →
      Continuous fun p => mParam n (d p) j' (w p) := fun j' d w hd hw =>
    (mParam_cont n j').comp (hd.prodMk hw)
  unfold seamOff
  refine Continuous.if_le ?_ (Continuous.if_le ?_ ?_ continuous_snd continuous_const ?_)
    continuous_snd continuous_const ?_
  · exact hm _ _ _ (by fun_prop) (hexp _ (by fun_prop))
  · exact (hm _ _ _ continuous_fst (hexp _ continuous_const)).add
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul
        ((hm _ _ _ continuous_fst (hexp _ continuous_const)).sub
          (hm _ _ _ continuous_fst (hexp _ continuous_const))))
  · exact hm _ _ _ (by fun_prop) (hexp _ (by fun_prop))
  · intro p hp
    simp only [hp]
    norm_num
  · intro p hp
    simp only [hp]
    norm_num

lemma fr0 : finRotate 3 0 = 1 := by decide
lemma fr1 : finRotate 3 1 = 2 := by decide
lemma fr2 : finRotate 3 2 = 0 := by decide

lemma seamOff_at_zero (n : ℕ) (δ : ℝ) (j : Fin n) :
    seamOff n δ j 0 = modelParam n j (Circle.exp (π / 2)) := by
  simp [seamOff, mParam_zero]

lemma seamOff_at_one (n : ℕ) (δ : ℝ) (j : Fin n) :
    seamOff n δ j 1 = modelParam n (finRotate n j) (Circle.exp (-(π / 2))) := by
  have h1 : ¬ ((1:ℝ) ≤ 1 / 3) := by norm_num
  have h2 : ¬ ((1:ℝ) ≤ 2 / 3) := by norm_num
  simp only [seamOff, if_neg h1, if_neg h2]
  norm_num [mParam_zero]

end Cap

end

noncomputable section
open Set Topology ModularFunctor ComplexConjugate Real

namespace Cap

lemma exp_re (θ : ℝ) : ((Circle.exp θ : Circle) : ℂ).re = cos θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
lemma exp_im (θ : ℝ) : ((Circle.exp θ : Circle) : ℂ).im = sin θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

lemma mc1 : modelCentre 3 1 = c1 := by simp only [modelCentre, c1, Fin.val_one]; norm_num
lemma mc2 : modelCentre 3 2 = c2 := by simp only [modelCentre, c2, Fin.val_two]; norm_num
lemma mr3 : modelRadius 3 = 1 / 6 := by norm_num [modelRadius]

lemma mParam0 (δ : ℝ) (w : ℂ) : mParam 3 δ 0 w = ((1 - δ : ℝ) : ℂ) * w := by simp [mParam]
lemma mParam1 (δ : ℝ) (w : ℂ) : mParam 3 δ 1 w = c1 + ((1 / 6 + δ : ℝ) : ℂ) * conj w := by
  simp only [mParam, Fin.val_one, one_ne_zero, if_false, mc1, mr3]
lemma mParam2 (δ : ℝ) (w : ℂ) : mParam 3 δ 2 w = c2 + ((1 / 6 + δ : ℝ) : ℂ) * conj w := by
  simp only [mParam, Fin.val_two, OfNat.ofNat_ne_zero, if_false, mc2, mr3]

lemma out_norm (ρ θ : ℝ) (hρ : 0 ≤ ρ) : ‖((ρ : ℝ) : ℂ) * (Circle.exp θ : ℂ)‖ = ρ := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]
lemma out_re (ρ θ : ℝ) : (((ρ : ℝ) : ℂ) * (Circle.exp θ : ℂ)).re = ρ * cos θ := by
  simp
lemma out_im (ρ θ : ℝ) : (((ρ : ℝ) : ℂ) * (Circle.exp θ : ℂ)).im = ρ * sin θ := by
  simp
lemma hole_norm (c : ℂ) (ρ θ : ℝ) (hρ : 0 ≤ ρ) :
    ‖c + ((ρ : ℝ) : ℂ) * conj (Circle.exp θ : ℂ) - c‖ = ρ := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hρ]
lemma hole_re (c ρ θ : ℝ) : (((c : ℝ) : ℂ) + ((ρ : ℝ) : ℂ) * conj (Circle.exp θ : ℂ)).re = c + ρ * cos θ := by
  simp
lemma hole_im (c ρ θ : ℝ) : (((c : ℝ) : ℂ) + ((ρ : ℝ) : ℂ) * conj (Circle.exp θ : ℂ)).im = -(ρ * sin θ) := by
  simp

lemma exp_pi : ((Circle.exp π : Circle) : ℂ) = -1 := by
  apply Complex.ext <;> simp
lemma exp_neg_pi : ((Circle.exp (-π) : Circle) : ℂ) = -1 := by
  apply Complex.ext <;> simp
lemma exp_zero' : ((Circle.exp 0 : Circle) : ℂ) = 1 := by simp

/-- piece formulas, seam 0 -/
lemma s0A {δ t : ℝ} (ht : t ≤ 1 / 3) :
    seamOff 3 δ 0 t = ((1 - 3 * t * δ : ℝ) : ℂ) * (Circle.exp (π / 2 + 3 * t * (π - π / 2)) : ℂ) := by
  simp only [seamOff, if_pos ht, mParam0, Fin.val_zero, if_true]
lemma s0B {δ t : ℝ} (h1 : ¬ t ≤ 1 / 3) (h2 : t ≤ 2 / 3) :
    seamOff 3 δ 0 t = ((-(1 - δ) + (3 * t - 1) * (1 / 2 - 2 * δ) : ℝ) : ℂ) := by
  simp only [seamOff, if_neg h1, if_pos h2, fr0, mParam0, mParam1, Fin.val_zero, if_true,
    Fin.val_one, one_ne_zero, if_false, exp_pi, exp_neg_pi, c1]
  simp only [map_neg, map_one]
  push_cast
  ring
lemma s0C {δ t : ℝ} (h1 : ¬ t ≤ 1 / 3) (h2 : ¬ t ≤ 2 / 3) :
    seamOff 3 δ 0 t = c1 + ((1 / 6 + (3 - 3 * t) * δ : ℝ) : ℂ) *
      conj (Circle.exp (-π + (3 * t - 2) * (-(π / 2) - -π)) : ℂ) := by
  simp only [seamOff, if_neg h1, if_neg h2, fr0, mParam1, Fin.val_one, one_ne_zero, if_false]

/-- seam 1 -/
lemma s1A {δ t : ℝ} (ht : t ≤ 1 / 3) :
    seamOff 3 δ 1 t = c1 + ((1 / 6 + 3 * t * δ : ℝ) : ℂ) *
      conj (Circle.exp (π / 2 + 3 * t * (0 - π / 2)) : ℂ) := by
  simp only [seamOff, if_pos ht, mParam1, Fin.val_one, one_ne_zero, if_false]
lemma s1B {δ t : ℝ} (h1 : ¬ t ≤ 1 / 3) (h2 : t ≤ 2 / 3) :
    seamOff 3 δ 1 t = ((-(1 / 6) + δ + (3 * t - 1) * (1 / 3 - 2 * δ) : ℝ) : ℂ) := by
  simp only [seamOff, if_neg h1, if_pos h2, fr1, mParam1, mParam2, Fin.val_one, one_ne_zero,
    if_false, Fin.val_two, OfNat.ofNat_ne_zero, exp_zero', exp_neg_pi, c1, c2]
  simp only [map_neg, map_one]
  push_cast
  ring
lemma s1C {δ t : ℝ} (h1 : ¬ t ≤ 1 / 3) (h2 : ¬ t ≤ 2 / 3) :
    seamOff 3 δ 1 t = c2 + ((1 / 6 + (3 - 3 * t) * δ : ℝ) : ℂ) *
      conj (Circle.exp (-π + (3 * t - 2) * (-(π / 2) - -π)) : ℂ) := by
  simp only [seamOff, if_neg h1, if_neg h2, fr1, mParam2, Fin.val_two, OfNat.ofNat_ne_zero, if_false]

/-- seam 2 -/
lemma s2A {δ t : ℝ} (ht : t ≤ 1 / 3) :
    seamOff 3 δ 2 t = c2 + ((1 / 6 + 3 * t * δ : ℝ) : ℂ) *
      conj (Circle.exp (π / 2 + 3 * t * (0 - π / 2)) : ℂ) := by
  simp only [seamOff, if_pos ht, mParam2, Fin.val_two, OfNat.ofNat_ne_zero, if_false]
lemma s2B {δ t : ℝ} (h1 : ¬ t ≤ 1 / 3) (h2 : t ≤ 2 / 3) :
    seamOff 3 δ 2 t = ((1 / 2 + δ + (3 * t - 1) * (1 / 2 - 2 * δ) : ℝ) : ℂ) := by
  simp only [seamOff, if_neg h1, if_pos h2, fr2, mParam0, mParam2, Fin.val_zero, if_true,
    Fin.val_two, OfNat.ofNat_ne_zero, if_false, exp_zero', c2]
  simp only [map_one]
  push_cast
  ring
lemma s2C {δ t : ℝ} (h1 : ¬ t ≤ 1 / 3) (h2 : ¬ t ≤ 2 / 3) :
    seamOff 3 δ 2 t = ((1 - (3 - 3 * t) * δ : ℝ) : ℂ) *
      (Circle.exp (0 + (3 * t - 2) * (-(π / 2) - 0)) : ℂ) := by
  simp only [seamOff, if_neg h1, if_neg h2, fr2, mParam0, Fin.val_zero, if_true]

end Cap

end

noncomputable section
open Set Topology ModularFunctor ComplexConjugate Real

namespace Cap

lemma tri_c1 (z : ℂ) : ‖z‖ ≤ ‖z - c1‖ + 1 / 3 ∧ ‖z - c1‖ ≤ ‖z‖ + 1 / 3 := by
  have h1 := norm_add_le (z - c1) c1
  have h2 := norm_sub_le z c1
  rw [sub_add_cancel, norm_c1] at h1
  rw [norm_c1] at h2
  exact ⟨h1, h2⟩

lemma tri_c2 (z : ℂ) : ‖z‖ ≤ ‖z - c2‖ + 1 / 3 ∧ ‖z - c2‖ ≤ ‖z‖ + 1 / 3 := by
  have h1 := norm_add_le (z - c2) c2
  have h2 := norm_sub_le z c2
  rw [sub_add_cancel, norm_c2] at h1
  rw [norm_c2] at h2
  exact ⟨h1, h2⟩

lemma tri_c12 (z : ℂ) : 2 / 3 ≤ ‖z - c1‖ + ‖z - c2‖ := by
  have := norm_sub_le (z - c2) (z - c1)
  rw [show z - c2 - (z - c1) = c1 - c2 by ring, norm_c12] at this
  linarith

lemma real_norm (x : ℝ) : ‖((x : ℝ) : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
lemma real_norm_c1 (x : ℝ) : ‖((x : ℝ) : ℂ) - c1‖ = |x + 1 / 3| := by
  rw [c1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; congr 1; ring
lemma real_norm_c2 (x : ℝ) : ‖((x : ℝ) : ℂ) - c2‖ = |x - 1 / 3| := by
  rw [c2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

section
variable {δ t : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 12) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
include hδ0 hδ1 ht0 ht1

lemma seam0_data :
    (t ≤ 1 / 3 ∧ ‖seamOff 3 δ 0 t‖ = 1 - 3 * t * δ ∧ (seamOff 3 δ 0 t).re ≤ 0 ∧ 0 ≤ (seamOff 3 δ 0 t).im) ∨
    (1 / 3 ≤ t ∧ t ≤ 2 / 3 ∧ seamOff 3 δ 0 t = ((-(1 - δ) + (3 * t - 1) * (1 / 2 - 2 * δ) : ℝ) : ℂ)) ∨
    (2 / 3 ≤ t ∧ ‖seamOff 3 δ 0 t - c1‖ = 1 / 6 + (3 - 3 * t) * δ ∧ (seamOff 3 δ 0 t).re ≤ -(1 / 3) ∧
      0 ≤ (seamOff 3 δ 0 t).im) := by
  have hπ := Real.pi_pos
  by_cases h1 : t ≤ 1 / 3
  · left
    have hρ : 0 ≤ 1 - 3 * t * δ := by nlinarith
    have ha : π / 2 ≤ π / 2 + 3 * t * (π - π / 2) := by nlinarith
    have hb : π / 2 + 3 * t * (π - π / 2) ≤ π := by nlinarith
    rw [s0A h1]
    refine ⟨h1, out_norm _ _ hρ, ?_, ?_⟩
    · rw [out_re]
      exact mul_nonpos_of_nonneg_of_nonpos hρ (Real.cos_nonpos_of_pi_div_two_le_of_le ha (by linarith))
    · rw [out_im]
      exact mul_nonneg hρ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hb)
  · by_cases h2 : t ≤ 2 / 3
    · exact Or.inr (Or.inl ⟨(not_le.1 h1).le, h2, s0B h1 h2⟩)
    · right; right
      have h2' : 2 / 3 ≤ t := (not_le.1 h2).le
      have hρ : 0 ≤ 1 / 6 + (3 - 3 * t) * δ := by nlinarith
      have ha : -π ≤ -π + (3 * t - 2) * (-(π / 2) - -π) := by nlinarith
      have hb : -π + (3 * t - 2) * (-(π / 2) - -π) ≤ -(π / 2) := by nlinarith
      rw [s0C h1 h2]
      refine ⟨h2', hole_norm _ _ _ hρ, ?_, ?_⟩
      · rw [c1, hole_re]
        have : cos (-π + (3 * t - 2) * (-(π / 2) - -π)) ≤ 0 := by
          rw [← Real.cos_neg]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
        nlinarith
      · rw [c1, hole_im]
        have : sin (-π + (3 * t - 2) * (-(π / 2) - -π)) ≤ 0 :=
          Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) ha
        nlinarith

omit hδ1 in
lemma seam1_data :
    (t ≤ 1 / 3 ∧ ‖seamOff 3 δ 1 t - c1‖ = 1 / 6 + 3 * t * δ ∧ -(1 / 3) ≤ (seamOff 3 δ 1 t).re ∧
      (seamOff 3 δ 1 t).im ≤ 0 ∧ (-(1 / 3) < (seamOff 3 δ 1 t).re ∨ (seamOff 3 δ 1 t).im < 0)) ∨
    (1 / 3 ≤ t ∧ t ≤ 2 / 3 ∧
      seamOff 3 δ 1 t = ((-(1 / 6) + δ + (3 * t - 1) * (1 / 3 - 2 * δ) : ℝ) : ℂ)) ∨
    (2 / 3 ≤ t ∧ ‖seamOff 3 δ 1 t - c2‖ = 1 / 6 + (3 - 3 * t) * δ ∧ (seamOff 3 δ 1 t).re ≤ 1 / 3 ∧
      0 ≤ (seamOff 3 δ 1 t).im) := by
  have hπ := Real.pi_pos
  by_cases h1 : t ≤ 1 / 3
  · left
    have hρ : 0 < 1 / 6 + 3 * t * δ := by nlinarith
    have ha : 0 ≤ π / 2 + 3 * t * (0 - π / 2) := by nlinarith
    have hb : π / 2 + 3 * t * (0 - π / 2) ≤ π / 2 := by nlinarith
    have hc : 0 ≤ cos (π / 2 + 3 * t * (0 - π / 2)) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hb
    have hs : 0 ≤ sin (π / 2 + 3 * t * (0 - π / 2)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith)
    rw [s1A h1]
    refine ⟨h1, hole_norm _ _ _ hρ.le, ?_, ?_, ?_⟩
    · rw [c1, hole_re]; nlinarith
    · rw [c1, hole_im]; nlinarith
    · rw [c1, hole_re, hole_im]
      rcases hc.lt_or_eq with hc' | hc'
      · left; nlinarith
      · right
        have hsq := Real.sin_sq_add_cos_sq (π / 2 + 3 * t * (0 - π / 2))
        rw [← hc'] at hsq
        have hs' : 0 < sin (π / 2 + 3 * t * (0 - π / 2)) := by
          rcases hs.lt_or_eq with h | h
          · exact h
          · rw [← h] at hsq; norm_num at hsq
        nlinarith
  · by_cases h2 : t ≤ 2 / 3
    · exact Or.inr (Or.inl ⟨(not_le.1 h1).le, h2, s1B h1 h2⟩)
    · right; right
      have h2' : 2 / 3 ≤ t := (not_le.1 h2).le
      have hρ : 0 ≤ 1 / 6 + (3 - 3 * t) * δ := by nlinarith
      have ha : -π ≤ -π + (3 * t - 2) * (-(π / 2) - -π) := by nlinarith
      have hb : -π + (3 * t - 2) * (-(π / 2) - -π) ≤ -(π / 2) := by nlinarith
      rw [s1C h1 h2]
      refine ⟨h2', hole_norm _ _ _ hρ, ?_, ?_⟩
      · rw [c2, hole_re]
        have : cos (-π + (3 * t - 2) * (-(π / 2) - -π)) ≤ 0 := by
          rw [← Real.cos_neg]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
        nlinarith
      · rw [c2, hole_im]
        have : sin (-π + (3 * t - 2) * (-(π / 2) - -π)) ≤ 0 :=
          Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) ha
        nlinarith

lemma seam2_data :
    (t ≤ 1 / 3 ∧ ‖seamOff 3 δ 2 t - c2‖ = 1 / 6 + 3 * t * δ ∧ 1 / 3 ≤ (seamOff 3 δ 2 t).re ∧
      (seamOff 3 δ 2 t).im ≤ 0) ∨
    (1 / 3 ≤ t ∧ t ≤ 2 / 3 ∧
      seamOff 3 δ 2 t = ((1 / 2 + δ + (3 * t - 1) * (1 / 2 - 2 * δ) : ℝ) : ℂ)) ∨
    (2 / 3 ≤ t ∧ ‖seamOff 3 δ 2 t‖ = 1 - (3 - 3 * t) * δ ∧ 0 ≤ (seamOff 3 δ 2 t).re ∧
      (seamOff 3 δ 2 t).im ≤ 0) := by
  have hπ := Real.pi_pos
  by_cases h1 : t ≤ 1 / 3
  · left
    have hρ : 0 ≤ 1 / 6 + 3 * t * δ := by nlinarith
    have ha : 0 ≤ π / 2 + 3 * t * (0 - π / 2) := by nlinarith
    have hb : π / 2 + 3 * t * (0 - π / 2) ≤ π / 2 := by nlinarith
    have hc : 0 ≤ cos (π / 2 + 3 * t * (0 - π / 2)) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hb
    have hs : 0 ≤ sin (π / 2 + 3 * t * (0 - π / 2)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith)
    rw [s2A h1]
    refine ⟨h1, hole_norm _ _ _ hρ, ?_, ?_⟩
    · rw [c2, hole_re]; nlinarith
    · rw [c2, hole_im]; nlinarith
  · by_cases h2 : t ≤ 2 / 3
    · exact Or.inr (Or.inl ⟨(not_le.1 h1).le, h2, s2B h1 h2⟩)
    · right; right
      have h2' : 2 / 3 ≤ t := (not_le.1 h2).le
      have hρ : 0 ≤ 1 - (3 - 3 * t) * δ := by nlinarith
      have ha : -(π / 2) ≤ 0 + (3 * t - 2) * (-(π / 2) - 0) := by nlinarith
      have hb : 0 + (3 * t - 2) * (-(π / 2) - 0) ≤ 0 := by nlinarith
      rw [s2C h1 h2]
      refine ⟨h2', out_norm _ _ hρ, ?_, ?_⟩
      · rw [out_re]
        exact mul_nonneg hρ (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ha (by linarith))
      · rw [out_im]
        exact mul_nonpos_of_nonneg_of_nonpos hρ
          (Real.sin_nonpos_of_nonpos_of_neg_pi_le hb (by linarith))

end

end Cap

end

noncomputable section
open Set Topology ModularFunctor ComplexConjugate Real

namespace Cap

lemma abs_re_sub_le (z c : ℂ) : |z.re - c.re| ≤ ‖z - c‖ := by
  have := Complex.abs_re_le_norm (z - c)
  rwa [Complex.sub_re] at this

theorem seam_mem {δ t : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 12) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (j : Fin 3) :
    seamOff 3 δ j t ∈ modelSurface 3 := by
  rw [mem_model3]
  fin_cases j
  · show ‖seamOff 3 δ 0 t‖ ≤ 1 ∧ 1 / 6 ≤ ‖seamOff 3 δ 0 t - c1‖ ∧ 1 / 6 ≤ ‖seamOff 3 δ 0 t - c2‖
    obtain ⟨a1, a2⟩ := tri_c1 (seamOff 3 δ 0 t); obtain ⟨b1, b2⟩ := tri_c2 (seamOff 3 δ 0 t)
    have a3 := tri_c12 (seamOff 3 δ 0 t)
    rcases seam0_data hδ0 hδ1 ht0 ht1 with ⟨h1, hn, -, -⟩ | ⟨h1, h2, hz⟩ | ⟨h2, hn, -, -⟩
    · have : 3 * t * δ ≤ 1 / 12 := by nlinarith
      have : 0 ≤ 3 * t * δ := by positivity
      exact ⟨by linarith, by linarith, by linarith⟩
    · obtain ⟨x, hx1, hx2, hz'⟩ : ∃ x : ℝ, -(1 - δ) ≤ x ∧ x ≤ -(1 / 2 + δ) ∧ seamOff 3 δ 0 t = (x : ℂ) := by
        have e1 : 0 ≤ (3 * t - 1) * (1 / 2 - 2 * δ) := mul_nonneg (by linarith) (by linarith)
        have e2 : 0 ≤ (2 - 3 * t) * (1 / 2 - 2 * δ) := mul_nonneg (by linarith) (by linarith)
        exact ⟨_, by nlinarith, by nlinarith, hz⟩
      rw [hz', real_norm, real_norm_c1, real_norm_c2, abs_of_nonpos (show x ≤ 0 by linarith),
        abs_of_nonpos (show x + 1 / 3 ≤ 0 by linarith), abs_of_nonpos (show x - 1 / 3 ≤ 0 by linarith)]
      exact ⟨by linarith, by linarith, by linarith⟩
    · have : 0 ≤ (3 - 3 * t) * δ := mul_nonneg (by linarith) hδ0
      have : (3 - 3 * t) * δ ≤ 1 / 12 := by nlinarith
      exact ⟨by linarith, by linarith, by linarith⟩
  · show ‖seamOff 3 δ 1 t‖ ≤ 1 ∧ 1 / 6 ≤ ‖seamOff 3 δ 1 t - c1‖ ∧ 1 / 6 ≤ ‖seamOff 3 δ 1 t - c2‖
    obtain ⟨a1, a2⟩ := tri_c1 (seamOff 3 δ 1 t); obtain ⟨b1, b2⟩ := tri_c2 (seamOff 3 δ 1 t)
    have a3 := tri_c12 (seamOff 3 δ 1 t)
    rcases seam1_data hδ0 ht0 ht1 with ⟨h1, hn, -, -, -⟩ | ⟨h1, h2, hz⟩ | ⟨h2, hn, -, -⟩
    · have : 3 * t * δ ≤ 1 / 12 := by nlinarith
      have : 0 ≤ 3 * t * δ := by positivity
      exact ⟨by linarith, by linarith, by linarith⟩
    · obtain ⟨x, hx1, hx2, hz'⟩ : ∃ x : ℝ, -(1 / 6) + δ ≤ x ∧ x ≤ 1 / 6 - δ ∧ seamOff 3 δ 1 t = (x : ℂ) := by
        have e1 : 0 ≤ (3 * t - 1) * (1 / 3 - 2 * δ) := mul_nonneg (by linarith) (by linarith)
        have e2 : 0 ≤ (2 - 3 * t) * (1 / 3 - 2 * δ) := mul_nonneg (by linarith) (by linarith)
        exact ⟨_, by nlinarith, by nlinarith, hz⟩
      rw [hz', real_norm, real_norm_c1, real_norm_c2, abs_of_nonneg (show 0 ≤ x + 1 / 3 by linarith),
        abs_of_nonpos (show x - 1 / 3 ≤ 0 by linarith)]
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · have : 0 ≤ (3 - 3 * t) * δ := mul_nonneg (by linarith) hδ0
      have : (3 - 3 * t) * δ ≤ 1 / 12 := by nlinarith
      exact ⟨by linarith, by linarith, by linarith⟩
  · show ‖seamOff 3 δ 2 t‖ ≤ 1 ∧ 1 / 6 ≤ ‖seamOff 3 δ 2 t - c1‖ ∧ 1 / 6 ≤ ‖seamOff 3 δ 2 t - c2‖
    obtain ⟨a1, a2⟩ := tri_c1 (seamOff 3 δ 2 t); obtain ⟨b1, b2⟩ := tri_c2 (seamOff 3 δ 2 t)
    have a3 := tri_c12 (seamOff 3 δ 2 t)
    rcases seam2_data hδ0 hδ1 ht0 ht1 with ⟨h1, hn, -, -⟩ | ⟨h1, h2, hz⟩ | ⟨h2, hn, -, -⟩
    · have : 3 * t * δ ≤ 1 / 12 := by nlinarith
      have : 0 ≤ 3 * t * δ := by positivity
      exact ⟨by linarith, by linarith, by linarith⟩
    · obtain ⟨x, hx1, hx2, hz'⟩ : ∃ x : ℝ, 1 / 2 + δ ≤ x ∧ x ≤ 1 - δ ∧ seamOff 3 δ 2 t = (x : ℂ) := by
        have e1 : 0 ≤ (3 * t - 1) * (1 / 2 - 2 * δ) := mul_nonneg (by linarith) (by linarith)
        have e2 : 0 ≤ (2 - 3 * t) * (1 / 2 - 2 * δ) := mul_nonneg (by linarith) (by linarith)
        exact ⟨_, by nlinarith, by nlinarith, hz⟩
      rw [hz', real_norm, real_norm_c1, real_norm_c2, abs_of_nonneg (show 0 ≤ x by linarith),
        abs_of_nonneg (show 0 ≤ x + 1 / 3 by linarith), abs_of_nonneg (show 0 ≤ x - 1 / 3 by linarith)]
      exact ⟨by linarith, by linarith, by linarith⟩
    · have : 0 ≤ (3 - 3 * t) * δ := mul_nonneg (by linarith) hδ0
      have : (3 - 3 * t) * δ ≤ 1 / 12 := by nlinarith
      exact ⟨by linarith, by linarith, by linarith⟩

end Cap

end

noncomputable section
open Set Topology ModularFunctor ComplexConjugate Real

namespace Cap

def kp : ℝ := 1 / 12

section
variable {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
include ht0 ht1

lemma d0 : (t ≤ 1 / 3 ∧ ‖seamOff 3 kp 0 t‖ = 1 - t / 4 ∧ (seamOff 3 kp 0 t).re ≤ 0 ∧ 0 ≤ (seamOff 3 kp 0 t).im) ∨
    (1 / 3 ≤ t ∧ t ≤ 2 / 3 ∧ seamOff 3 kp 0 t = ((t - 5 / 4 : ℝ) : ℂ)) ∨
    (2 / 3 ≤ t ∧ ‖seamOff 3 kp 0 t - c1‖ = 5 / 12 - t / 4 ∧ (seamOff 3 kp 0 t).re ≤ -(1 / 3) ∧
      0 ≤ (seamOff 3 kp 0 t).im) := by
  rcases seam0_data (δ := kp) (by norm_num [kp]) (by norm_num [kp]) ht0 ht1 with
    ⟨h1, hn, hr, hi⟩ | ⟨h1, h2, hz⟩ | ⟨h2, hn, hr, hi⟩
  · exact Or.inl ⟨h1, by rw [hn, kp]; ring, hr, hi⟩
  · exact Or.inr (Or.inl ⟨h1, h2, by rw [hz, kp]; congr 1; ring⟩)
  · exact Or.inr (Or.inr ⟨h2, by rw [hn, kp]; ring, hr, hi⟩)

lemma d1 : (t ≤ 1 / 3 ∧ ‖seamOff 3 kp 1 t - c1‖ = 1 / 6 + t / 4 ∧ -(1 / 3) ≤ (seamOff 3 kp 1 t).re ∧
      (seamOff 3 kp 1 t).im ≤ 0 ∧ (-(1 / 3) < (seamOff 3 kp 1 t).re ∨ (seamOff 3 kp 1 t).im < 0)) ∨
    (1 / 3 ≤ t ∧ t ≤ 2 / 3 ∧ seamOff 3 kp 1 t = ((t / 2 - 1 / 4 : ℝ) : ℂ)) ∨
    (2 / 3 ≤ t ∧ ‖seamOff 3 kp 1 t - c2‖ = 5 / 12 - t / 4 ∧ (seamOff 3 kp 1 t).re ≤ 1 / 3 ∧
      0 ≤ (seamOff 3 kp 1 t).im) := by
  rcases seam1_data (δ := kp) (by norm_num [kp]) ht0 ht1 with
    ⟨h1, hn, hr, hi, hs⟩ | ⟨h1, h2, hz⟩ | ⟨h2, hn, hr, hi⟩
  · exact Or.inl ⟨h1, by rw [hn, kp]; ring, hr, hi, hs⟩
  · exact Or.inr (Or.inl ⟨h1, h2, by rw [hz, kp]; congr 1; ring⟩)
  · exact Or.inr (Or.inr ⟨h2, by rw [hn, kp]; ring, hr, hi⟩)

lemma d2 : (t ≤ 1 / 3 ∧ ‖seamOff 3 kp 2 t - c2‖ = 1 / 6 + t / 4 ∧ 1 / 3 ≤ (seamOff 3 kp 2 t).re ∧
      (seamOff 3 kp 2 t).im ≤ 0) ∨
    (1 / 3 ≤ t ∧ t ≤ 2 / 3 ∧ seamOff 3 kp 2 t = ((t + 1 / 4 : ℝ) : ℂ)) ∨
    (2 / 3 ≤ t ∧ ‖seamOff 3 kp 2 t‖ = 3 / 4 + t / 4 ∧ 0 ≤ (seamOff 3 kp 2 t).re ∧
      (seamOff 3 kp 2 t).im ≤ 0) := by
  rcases seam2_data (δ := kp) (by norm_num [kp]) (by norm_num [kp]) ht0 ht1 with
    ⟨h1, hn, hr, hi⟩ | ⟨h1, h2, hz⟩ | ⟨h2, hn, hr, hi⟩
  · exact Or.inl ⟨h1, by rw [hn, kp]; ring, hr, hi⟩
  · exact Or.inr (Or.inl ⟨h1, h2, by rw [hz, kp]; congr 1; ring⟩)
  · exact Or.inr (Or.inr ⟨h2, by rw [hn, kp]; ring, hr, hi⟩)

end

/-- norms of a real point -/
lemma real_facts (x : ℝ) : ‖((x : ℝ) : ℂ)‖ = |x| ∧ ‖((x : ℝ) : ℂ) - c1‖ = |x + 1 / 3| ∧
    ‖((x : ℝ) : ℂ) - c2‖ = |x - 1 / 3| ∧ ((x : ℝ) : ℂ).re = x ∧ ((x : ℝ) : ℂ).im = 0 :=
  ⟨real_norm x, real_norm_c1 x, real_norm_c2 x, Complex.ofReal_re x, Complex.ofReal_im x⟩

def f0 (z : ℂ) : ℝ := if ‖z - c1‖ ≤ 1 / 4 then ‖z - c1‖ + 1 / 3 else ‖z‖
def F0 (t : ℝ) : ℝ := if t ≤ 1 / 3 then 1 - t / 4 else if t ≤ 2 / 3 then 5 / 4 - t else 3 / 4 - t / 4
def f1 (z : ℂ) : ℝ := if ‖z - c2‖ ≤ 1 / 4 then 2 / 3 - ‖z - c2‖ else ‖z - c1‖
def F1 (t : ℝ) : ℝ := if t ≤ 1 / 3 then 1 / 6 + t / 4 else if t ≤ 2 / 3 then t / 2 + 1 / 12 else 1 / 4 + t / 4
def f2 (z : ℂ) : ℝ := if ‖z - c2‖ ≤ 1 / 4 then ‖z - c2‖ + 1 / 3 else ‖z‖
def F2 (t : ℝ) : ℝ := if t ≤ 1 / 3 then 1 / 2 + t / 4 else if t ≤ 2 / 3 then t + 1 / 4 else 3 / 4 + t / 4

lemma prog0 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : f0 (seamOff 3 kp 0 t) = F0 t := by
  obtain ⟨a1, a2⟩ := tri_c1 (seamOff 3 kp 0 t)
  rcases d0 ht0 ht1 with ⟨h1, hn, -, -⟩ | ⟨h1, h2, hz⟩ | ⟨h2, hn, -, -⟩
  · simp only [f0, F0]; split_ifs <;> linarith
  · obtain ⟨e0, e1, -, -, -⟩ := real_facts (t - 5 / 4)
    rw [hz, f0, e0, e1, abs_of_nonpos (show t - 5 / 4 ≤ 0 by linarith),
      abs_of_nonpos (show t - 5 / 4 + 1 / 3 ≤ 0 by linarith)]
    simp only [F0]; split_ifs <;> linarith
  · simp only [f0, F0]; split_ifs <;> linarith

lemma prog1 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : f1 (seamOff 3 kp 1 t) = F1 t := by
  have a3 := tri_c12 (seamOff 3 kp 1 t)
  rcases d1 ht0 ht1 with ⟨h1, hn, -, -, -⟩ | ⟨h1, h2, hz⟩ | ⟨h2, hn, -, -⟩
  · simp only [f1, F1]; split_ifs <;> linarith
  · obtain ⟨-, e1, e2, -, -⟩ := real_facts (t / 2 - 1 / 4)
    rw [hz, f1, e1, e2, abs_of_nonneg (show 0 ≤ t / 2 - 1 / 4 + 1 / 3 by linarith),
      abs_of_nonpos (show t / 2 - 1 / 4 - 1 / 3 ≤ 0 by linarith)]
    simp only [F1]; split_ifs <;> linarith
  · simp only [f1, F1]; split_ifs <;> linarith

lemma prog2 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : f2 (seamOff 3 kp 2 t) = F2 t := by
  obtain ⟨b1, b2⟩ := tri_c2 (seamOff 3 kp 2 t)
  rcases d2 ht0 ht1 with ⟨h1, hn, -, -⟩ | ⟨h1, h2, hz⟩ | ⟨h2, hn, -, -⟩
  · simp only [f2, F2]; split_ifs <;> linarith
  · obtain ⟨e0, -, e2, -, -⟩ := real_facts (t + 1 / 4)
    rw [hz, f2, e0, e2, abs_of_nonneg (show 0 ≤ t + 1 / 4 by linarith),
      abs_of_nonneg (show 0 ≤ t + 1 / 4 - 1 / 3 by linarith)]
    simp only [F2]; split_ifs <;> linarith
  · simp only [f2, F2]; split_ifs <;> linarith

lemma F0_anti {t t' : ℝ} (h : t < t') : F0 t' < F0 t := by
  simp only [F0]; split_ifs <;> linarith
lemma F1_mono {t t' : ℝ} (h : t < t') : F1 t < F1 t' := by
  simp only [F1]; split_ifs <;> linarith
lemma F2_mono {t t' : ℝ} (h : t < t') : F2 t < F2 t' := by
  simp only [F2]; split_ifs <;> linarith

theorem seam_inj (j : Fin 3) {t t' : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ht0' : 0 ≤ t') (ht1' : t' ≤ 1)
    (h : seamOff 3 kp j t = seamOff 3 kp j t') : t = t' := by
  fin_cases j
  · have e : F0 t = F0 t' := by rw [← prog0 ht0 ht1, ← prog0 ht0' ht1']; exact congrArg f0 h
    rcases lt_trichotomy t t' with h' | h' | h'
    · exact absurd e (F0_anti h').ne'
    · exact h'
    · exact absurd e (F0_anti h').ne
  · have e : F1 t = F1 t' := by rw [← prog1 ht0 ht1, ← prog1 ht0' ht1']; exact congrArg f1 h
    rcases lt_trichotomy t t' with h' | h' | h'
    · exact absurd e (F1_mono h').ne
    · exact h'
    · exact absurd e (F1_mono h').ne'
  · have e : F2 t = F2 t' := by rw [← prog2 ht0 ht1, ← prog2 ht0' ht1']; exact congrArg f2 h
    rcases lt_trichotomy t t' with h' | h' | h'
    · exact absurd e (F2_mono h').ne
    · exact h'
    · exact absurd e (F2_mono h').ne'

end Cap

end

noncomputable section
open Set Topology ModularFunctor ComplexConjugate Real

namespace Cap

theorem seam_strict (j : Fin 3) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ‖seamOff 3 kp j t‖ < 1 ∧ 1 / 6 < ‖seamOff 3 kp j t - c1‖ ∧ 1 / 6 < ‖seamOff 3 kp j t - c2‖ := by
  fin_cases j
  · show ‖seamOff 3 kp 0 t‖ < 1 ∧ 1 / 6 < ‖seamOff 3 kp 0 t - c1‖ ∧ 1 / 6 < ‖seamOff 3 kp 0 t - c2‖
    obtain ⟨a1, a2⟩ := tri_c1 (seamOff 3 kp 0 t); obtain ⟨b1, b2⟩ := tri_c2 (seamOff 3 kp 0 t)
    have a3 := tri_c12 (seamOff 3 kp 0 t)
    rcases d0 h0.le h1.le with ⟨h, hn, -, -⟩ | ⟨h, h', hz⟩ | ⟨h, hn, -, -⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
    · obtain ⟨e0, e1, e2, -, -⟩ := real_facts (t - 5 / 4)
      rw [hz, e0, e1, e2, abs_of_nonpos (show t - 5 / 4 ≤ 0 by linarith),
        abs_of_nonpos (show t - 5 / 4 + 1 / 3 ≤ 0 by linarith),
        abs_of_nonpos (show t - 5 / 4 - 1 / 3 ≤ 0 by linarith)]
      exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
  · show ‖seamOff 3 kp 1 t‖ < 1 ∧ 1 / 6 < ‖seamOff 3 kp 1 t - c1‖ ∧ 1 / 6 < ‖seamOff 3 kp 1 t - c2‖
    obtain ⟨a1, a2⟩ := tri_c1 (seamOff 3 kp 1 t); obtain ⟨b1, b2⟩ := tri_c2 (seamOff 3 kp 1 t)
    have a3 := tri_c12 (seamOff 3 kp 1 t)
    rcases d1 h0.le h1.le with ⟨h, hn, -, -, -⟩ | ⟨h, h', hz⟩ | ⟨h, hn, -, -⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
    · obtain ⟨e0, e1, e2, -, -⟩ := real_facts (t / 2 - 1 / 4)
      rw [hz, e0, e1, e2, abs_of_nonneg (show 0 ≤ t / 2 - 1 / 4 + 1 / 3 by linarith),
        abs_of_nonpos (show t / 2 - 1 / 4 - 1 / 3 ≤ 0 by linarith)]
      exact ⟨by rw [abs_lt]; constructor <;> linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
  · show ‖seamOff 3 kp 2 t‖ < 1 ∧ 1 / 6 < ‖seamOff 3 kp 2 t - c1‖ ∧ 1 / 6 < ‖seamOff 3 kp 2 t - c2‖
    obtain ⟨a1, a2⟩ := tri_c1 (seamOff 3 kp 2 t); obtain ⟨b1, b2⟩ := tri_c2 (seamOff 3 kp 2 t)
    have a3 := tri_c12 (seamOff 3 kp 2 t)
    rcases d2 h0.le h1.le with ⟨h, hn, -, -⟩ | ⟨h, h', hz⟩ | ⟨h, hn, -, -⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
    · obtain ⟨e0, e1, e2, -, -⟩ := real_facts (t + 1 / 4)
      rw [hz, e0, e1, e2, abs_of_nonneg (show 0 ≤ t + 1 / 4 by linarith),
        abs_of_nonneg (show 0 ≤ t + 1 / 4 + 1 / 3 by linarith),
        abs_of_nonneg (show 0 ≤ t + 1 / 4 - 1 / 3 by linarith)]
      exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith⟩

def Inv0 (z : ℂ) : Prop :=
  0 ≤ z.im ∧ z.re ≤ 0 ∧ (7 / 12 < ‖z‖ ∨ (‖z - c1‖ ≤ 1 / 4 ∧ z.re ≤ -(1 / 3)))
def Inv1 (z : ℂ) : Prop :=
  ‖z‖ ≤ 7 / 12 ∧ (‖z - c1‖ ≤ 1 / 4 → (z.im ≤ 0 ∧ -(1 / 3) ≤ z.re)) ∧
    (‖z - c2‖ ≤ 1 / 4 → (0 ≤ z.im ∧ z.re ≤ 1 / 3)) ∧ (-(1 / 3) < z.re ∨ z.im < 0) ∧
    1 / 6 ≤ ‖z - c2‖
def Inv2 (z : ℂ) : Prop :=
  z.im ≤ 0 ∧ 0 ≤ z.re ∧ (7 / 12 < ‖z‖ ∨ (‖z - c2‖ ≤ 1 / 4 ∧ 1 / 3 ≤ z.re))

section
variable {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
include ht0 ht1

lemma inv0 : Inv0 (seamOff 3 kp 0 t) := by
  rcases d0 ht0 ht1 with ⟨h, hn, hr, hi⟩ | ⟨h, h', hz⟩ | ⟨h, hn, hr, hi⟩
  · exact ⟨hi, hr, Or.inl (by linarith)⟩
  · obtain ⟨e0, e1, -, e3, e4⟩ := real_facts (t - 5 / 4)
    rw [hz, Inv0, e0, e1, e3, e4, abs_of_nonpos (show t - 5 / 4 ≤ 0 by linarith),
      abs_of_nonpos (show t - 5 / 4 + 1 / 3 ≤ 0 by linarith)]
    refine ⟨le_rfl, by linarith, ?_⟩
    by_cases h2 : t < 2 / 3
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩
  · exact ⟨hi, by linarith, Or.inr ⟨by linarith, hr⟩⟩

lemma inv1 : Inv1 (seamOff 3 kp 1 t) := by
  obtain ⟨a1, a2⟩ := tri_c1 (seamOff 3 kp 1 t); obtain ⟨b1, b2⟩ := tri_c2 (seamOff 3 kp 1 t)
  have a3 := tri_c12 (seamOff 3 kp 1 t)
  rcases d1 ht0 ht1 with ⟨h, hn, hr, hi, hs⟩ | ⟨h, h', hz⟩ | ⟨h, hn, hr, hi⟩
  · exact ⟨by linarith, fun _ => ⟨hi, hr⟩, fun hc => by linarith, hs, by linarith⟩
  · obtain ⟨e0, e1, e2, e3, e4⟩ := real_facts (t / 2 - 1 / 4)
    rw [hz, Inv1, e0, e1, e2, e3, e4, abs_of_nonneg (show 0 ≤ t / 2 - 1 / 4 + 1 / 3 by linarith),
      abs_of_nonpos (show t / 2 - 1 / 4 - 1 / 3 ≤ 0 by linarith)]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun _ => ⟨le_rfl, by linarith⟩,
      fun _ => ⟨le_rfl, by linarith⟩, Or.inl (by linarith), by linarith⟩
  · have hre := abs_re_sub_le (seamOff 3 kp 1 t) c2
    have hc2 : c2.re = 1 / 3 := by simp [c2]
    rw [hc2] at hre
    have := (abs_le.1 hre).1
    exact ⟨by linarith, fun hc => by linarith, fun _ => ⟨hi, hr⟩, Or.inl (by linarith), by linarith⟩

lemma inv2 : Inv2 (seamOff 3 kp 2 t) := by
  rcases d2 ht0 ht1 with ⟨h, hn, hr, hi⟩ | ⟨h, h', hz⟩ | ⟨h, hn, hr, hi⟩
  · exact ⟨hi, by linarith, Or.inr ⟨by linarith, hr⟩⟩
  · obtain ⟨e0, -, e2, e3, e4⟩ := real_facts (t + 1 / 4)
    rw [hz, Inv2, e0, e2, e3, e4, abs_of_nonneg (show 0 ≤ t + 1 / 4 by linarith),
      abs_of_nonneg (show 0 ≤ t + 1 / 4 - 1 / 3 by linarith)]
    refine ⟨le_rfl, by linarith, ?_⟩
    by_cases h2 : 1 / 3 < t
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩
  · exact ⟨hi, hr, Or.inl (by linarith)⟩

end

lemma inv01 {z : ℂ} (h0 : Inv0 z) (h1 : Inv1 z) : False := by
  obtain ⟨i0, r0, h0⟩ := h0
  obtain ⟨n1, p1, -, s1, -⟩ := h1
  rcases h0 with h0 | ⟨hc, hr⟩
  · linarith
  · obtain ⟨hi, hr'⟩ := p1 hc
    rcases s1 with s | s <;> linarith

lemma inv12 {z : ℂ} (h1 : Inv1 z) (h2 : Inv2 z) : False := by
  obtain ⟨n1, -, p2, -, q1⟩ := h1
  obtain ⟨i2, r2, h2⟩ := h2
  rcases h2 with h2 | ⟨hc, hr⟩
  · linarith
  · obtain ⟨hi, hr'⟩ := p2 hc
    have hz : z = c2 := by
      apply Complex.ext
      · simp only [c2, Complex.ofReal_re]; linarith
      · simp only [c2, Complex.ofReal_im]; linarith
    rw [hz, sub_self, norm_zero] at q1
    linarith

lemma inv02 {z : ℂ} (h0 : Inv0 z) (h2 : Inv2 z) : False := by
  obtain ⟨i0, r0, h0⟩ := h0
  obtain ⟨i2, r2, -⟩ := h2
  have hz : z = 0 := by
    apply Complex.ext
    · simp only [Complex.zero_re]; linarith
    · simp only [Complex.zero_im]; linarith
  rcases h0 with h0 | ⟨-, hr⟩
  · rw [hz, norm_zero] at h0; linarith
  · rw [hz, Complex.zero_re] at hr; linarith

end Cap

end

noncomputable section
open Set Topology ModularFunctor ComplexConjugate Real

namespace Cap

/-- sign preservation of imaginary part -/
def ImS (f : ℂ → ℂ) : Prop := ∀ z, (0 ≤ (f z).im ↔ 0 ≤ z.im) ∧ ((f z).im ≤ 0 ↔ z.im ≤ 0)

lemma ImS.comp {f g : ℂ → ℂ} (hf : ImS f) (hg : ImS g) : ImS (f ∘ g) := fun z =>
  ⟨(hf (g z)).1.trans (hg z).1, (hf (g z)).2.trans (hg z).2⟩

lemma ImS.eq_zero {f : ℂ → ℂ} (hf : ImS f) (z : ℂ) : (f z).im = 0 ↔ z.im = 0 := by
  constructor
  · intro h; exact le_antisymm ((hf z).2.1 h.le) ((hf z).1.1 h.ge)
  · intro h; exact le_antisymm ((hf z).2.2 h.le) ((hf z).1.2 h.ge)

lemma ImS_Fh (c : ℂ) (hc : c.im = 0) {r : ℝ} (hr : 0 < r) : ImS (Fh c r) := by
  intro z
  obtain ⟨a, ha, hpos, h⟩ := Fh_ray (c := c) hr z
  have him : (Fh c r z).im = a * z.im := by
    rw [h]; simp [hc]
  by_cases hz : z = c
  · have h0 : z.im = 0 := by rw [hz, hc]
    rw [him, h0, mul_zero]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have ha' := hpos hz
    rw [him]
    exact ⟨mul_nonneg_iff_of_pos_left ha', ⟨fun h' => by nlinarith, fun h' => by nlinarith⟩⟩

lemma ImS_rad {f : ℂ → ℂ} (h : ∀ z, ∃ a : ℝ, 0 ≤ a ∧ (z ≠ 0 → 0 < a) ∧ f z = a • z) : ImS f := by
  intro z
  obtain ⟨a, ha, hpos, h⟩ := h z
  have him : (f z).im = a * z.im := by rw [h]; simp
  by_cases hz : z = 0
  · subst hz; rw [him]; simp
  · have ha' := hpos hz
    rw [him]
    exact ⟨mul_nonneg_iff_of_pos_left ha', ⟨fun h' => by nlinarith, fun h' => by nlinarith⟩⟩

lemma ImS_Fo : ImS Fo := ImS_rad Fo_ray
lemma ImS_FS : ImS FS := ImS_rad FS_ray
lemma ImS_Esl : ImS Esl := fun z => by rw [Esl_im]; exact ⟨Iff.rfl, Iff.rfl⟩

lemma c1_im : c1.im = 0 := by simp [c1]
lemma c2_im : c2.im = 0 := by simp [c2]
lemma c1_re : c1.re = -(1 / 3) := by simp [c1]
lemma c2_re : c2.re = 1 / 3 := by simp [c2]

lemma ImS_cP : ImS cP := ImS_Fo.comp ((ImS_Fh c1 c1_im r6).comp (ImS_Fh c2 c2_im r6))
lemma ImS_cA : ImS cA :=
  ImS_FS.comp (ImS_Esl.comp (ImS_Fo.comp (ImS_Fh c1 c1_im r6)))

lemma cA_slit (w : ℂ) (h : (cP w).im ≠ 0 ∨ -(1 / 3) < (cP w).re) : cA w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : (cP w).im = 0
  · left
    have hre : -(1 / 3) < (cP w).re := by
      rcases h with h | h
      · exact absurd him h
      · exact h
    have hw : w.im = 0 := (ImS_cP.eq_zero w).1 him
    have hQ : -(1 / 3) < (Fo (Fh c1 (1 / 6) (Fh c2 (1 / 6) w))).re ↔
        -(1 / 3) < (Fo (Fh c1 (1 / 6) w)).re :=
      Fh_pres r6 (fun z => -(1 / 3) < (Fo (Fh c1 (1 / 6) z)).re) (fun z hz => by
        have h1 := tri_c12 z
        have h2 := (tri_c2 z).1
        have h3 := abs_re_sub_le z c2
        rw [c2_re] at h3
        have := (abs_le.1 h3).1
        show -(1 / 3) < (Fo (Fh c1 (1 / 6) z)).re
        rw [Fh_far (by linarith), Fo_near (by linarith)]
        linarith) w
    have hx : -(1 / 3) < (Fo (Fh c1 (1 / 6) w)).re := hQ.1 hre
    set x := Fo (Fh c1 (1 / 6) w) with hxdef
    have hxim : x.im = 0 := ((ImS_Fo.comp (ImS_Fh c1 c1_im r6)).eq_zero w).2 hw
    have hxn : ‖x‖ = |x.re| := by
      have : x = ((x.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hxim])
      rw [this, Complex.norm_real, Real.norm_eq_abs]; simp
    have hy : 0 < (Esl x).re := by
      rw [Esl_re]
      by_cases hn : ‖x‖ ≤ 1 / 2
      · rw [phi_near hn]; linarith
      · have hp := phi_nonneg ‖x‖
        rw [hxn] at hn
        have : 1 / 2 < x.re := by
          rcases abs_cases x.re with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1] at hn; linarith
          · rw [h1] at hn; linarith
        linarith
    show 0 < (FS (Esl x)).re
    obtain ⟨a, -, hpos, ha⟩ := FS_ray (Esl x)
    have hne : Esl x ≠ 0 := fun h0 => by rw [h0] at hy; simp at hy
    rw [ha]
    simp only [Complex.smul_re, smul_eq_mul]
    exact mul_pos (hpos hne) hy
  · right
    intro h0
    exact him ((ImS_cP.eq_zero w).2 ((ImS_cA.eq_zero w).1 h0))

lemma cA_im_nonneg (w : ℂ) (h : 0 ≤ (cP w).im) : 0 ≤ (cA w).im :=
  (ImS_cA w).1.2 ((ImS_cP w).1.1 h)

lemma cA_ball (w : ℂ) (h : ‖w - c2‖ ≤ 1 / 6) : cA w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 := tri_c12 w
  have h2 := (tri_c2 w).1
  have h3 := abs_re_sub_le w c2
  rw [c2_re] at h3
  have h4 := (abs_le.1 h3).1
  show 0 < (FS (Esl (Fo (Fh c1 (1 / 6) w)))).re
  rw [Fh_far (by linarith), Fo_near (by linarith)]
  have hy : 0 < (Esl w).re := by
    rw [Esl_re, phi_near (by linarith)]; linarith
  obtain ⟨a, -, hpos, ha⟩ := FS_ray (Esl w)
  have hne : Esl w ≠ 0 := fun h0 => by rw [h0] at hy; simp at hy
  rw [ha]
  simp only [Complex.smul_re, smul_eq_mul]
  exact mul_pos (hpos hne) hy

end Cap

end

noncomputable section
open Set Topology ModularFunctor ComplexConjugate Real

namespace Cap

theorem homotopic_of_arg (S : Set ℂ) (hS : ContinuousOn Complex.arg S) {x y : modelSurface 2}
    (p q : Path x y) (hp : ∀ t, (p t : ℂ) ∈ S) (hq : ∀ t, (q t : ℂ) ∈ S) : p.Homotopic q := by
  have hpc : Continuous fun t : unitInterval => Complex.arg (p t : ℂ) :=
    hS.comp_continuous (continuous_subtype_val.comp p.continuous) hp
  have hqc : Continuous fun t : unitInterval => Complex.arg (q t : ℂ) :=
    hS.comp_continuous (continuous_subtype_val.comp q.continuous) hq
  have hpn : Continuous fun t : unitInterval => ‖(p t : ℂ)‖ :=
    continuous_norm.comp (continuous_subtype_val.comp p.continuous)
  have hqn : Continuous fun t : unitInterval => ‖(q t : ℂ)‖ :=
    continuous_norm.comp (continuous_subtype_val.comp q.continuous)
  let F : unitInterval × unitInterval → ℂ := fun st =>
    (((1 - (st.1 : ℝ)) * ‖(p st.2 : ℂ)‖ + (st.1 : ℝ) * ‖(q st.2 : ℂ)‖ : ℝ) : ℂ) *
      Complex.exp ((((1 - (st.1 : ℝ)) * Complex.arg (p st.2 : ℂ) +
        (st.1 : ℝ) * Complex.arg (q st.2 : ℂ) : ℝ) : ℂ) * Complex.I)
  have hF : Continuous F := by
    have h1 : Continuous fun st : unitInterval × unitInterval => (st.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 := hpn.comp (continuous_snd : Continuous fun st : unitInterval × unitInterval => st.2)
    have h3 := hqn.comp (continuous_snd : Continuous fun st : unitInterval × unitInterval => st.2)
    have h4 := hpc.comp (continuous_snd : Continuous fun st : unitInterval × unitInterval => st.2)
    have h5 := hqc.comp (continuous_snd : Continuous fun st : unitInterval × unitInterval => st.2)
    simp only [Function.comp_def] at h2 h3 h4 h5
    exact (Complex.continuous_ofReal.comp (((continuous_const.sub h1).mul h2).add (h1.mul h3))).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (((continuous_const.sub h1).mul h4).add (h1.mul h5))).mul continuous_const))
  have hmem : ∀ st, F st ∈ modelSurface 2 := by
    intro st
    obtain ⟨p1, p2⟩ := (mem_model2 _).1 (p st.2).2
    obtain ⟨q1, q2⟩ := (mem_model2 _).1 (q st.2).2
    have s0 := st.1.2.1; have s1 := st.1.2.2
    have hn : ‖F st‖ = (1 - (st.1 : ℝ)) * ‖(p st.2 : ℂ)‖ + (st.1 : ℝ) * ‖(q st.2 : ℂ)‖ := by
      simp only [F]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg]
      have := norm_nonneg (p st.2 : ℂ); have := norm_nonneg (q st.2 : ℂ)
      nlinarith
    rw [mem_model2, hn]
    constructor <;> nlinarith
  have hF0 : ∀ (z : modelSurface 2) (a : ℝ),
      (((1 - a) * ‖(z : ℂ)‖ + a * ‖(z : ℂ)‖ : ℝ) : ℂ) * Complex.exp ((((1 - a) * Complex.arg (z : ℂ) +
        a * Complex.arg (z : ℂ) : ℝ) : ℂ) * Complex.I) = z := by
    intro z a
    have e1 : (1 - a) * ‖(z : ℂ)‖ + a * ‖(z : ℂ)‖ = ‖(z : ℂ)‖ := by ring
    have e2 : (1 - a) * Complex.arg (z : ℂ) + a * Complex.arg (z : ℂ) = Complex.arg (z : ℂ) := by ring
    rw [e1, e2, Complex.norm_mul_exp_arg_mul_I]
  refine ⟨⟨⟨⟨fun st => ⟨F st, hmem st⟩, hF.subtype_mk _⟩, fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩
  · apply Subtype.ext
    show F (0, t) = p t
    simp only [F, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    exact Complex.norm_mul_exp_arg_mul_I _
  · apply Subtype.ext
    show F (1, t) = q t
    simp only [F, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    exact Complex.norm_mul_exp_arg_mul_I _
  · apply Subtype.ext
    show F (s, t) = p t
    rcases ht with rfl | ht
    · simp only [F, p.source, q.source]; exact hF0 x _
    · rw [Set.mem_singleton_iff] at ht; subst ht
      simp only [F, p.target, q.target]; exact hF0 y _

theorem homotopic_disk {x y : modelSurface 1} (p q : Path x y) : p.Homotopic q := by
  let F : unitInterval × unitInterval → ℂ := fun st =>
    (1 - (st.1 : ℝ)) • (p st.2 : ℂ) + (st.1 : ℝ) • (q st.2 : ℂ)
  have hF : Continuous F := by
    have h1 : Continuous fun st : unitInterval × unitInterval => (st.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun st : unitInterval × unitInterval => (p st.2 : ℂ) :=
      continuous_subtype_val.comp (p.continuous.comp continuous_snd)
    have h3 : Continuous fun st : unitInterval × unitInterval => (q st.2 : ℂ) :=
      continuous_subtype_val.comp (q.continuous.comp continuous_snd)
    exact ((continuous_const.sub h1).smul h2).add (h1.smul h3)
  have hmem : ∀ st, F st ∈ modelSurface 1 := by
    intro st
    have p1 := (mem_model1 _).1 (p st.2).2
    have q1 := (mem_model1 _).1 (q st.2).2
    have s0 := st.1.2.1; have s1 := st.1.2.2
    rw [mem_model1]
    calc ‖F st‖ ≤ ‖(1 - (st.1 : ℝ)) • (p st.2 : ℂ)‖ + ‖(st.1 : ℝ) • (q st.2 : ℂ)‖ := norm_add_le _ _
      _ = (1 - (st.1 : ℝ)) * ‖(p st.2 : ℂ)‖ + (st.1 : ℝ) * ‖(q st.2 : ℂ)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
          abs_of_nonneg s0]
      _ ≤ 1 := by nlinarith
  refine ⟨⟨⟨⟨fun st => ⟨F st, hmem st⟩, hF.subtype_mk _⟩, fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩
  · apply Subtype.ext
    show F (0, t) = p t
    simp [F]
  · apply Subtype.ext
    show F (1, t) = q t
    simp [F]
  · apply Subtype.ext
    show F (s, t) = p t
    rcases ht with rfl | ht
    · simp only [F, p.source, q.source]; rw [← add_smul]; simp
    · rw [Set.mem_singleton_iff] at ht; subst ht
      simp only [F, p.target, q.target]; rw [← add_smul]; simp

end Cap

end

noncomputable section
open Set Topology ModularFunctor ComplexConjugate Real

namespace Cap

lemma m2P0 (δ : ℝ) (w : ℂ) : mParam 2 δ 0 w = ((1 - δ : ℝ) : ℂ) * w := by simp [mParam]
lemma m2P1 (δ : ℝ) (w : ℂ) : mParam 2 δ 1 w = (0 : ℂ) + ((1 / 4 + δ : ℝ) : ℂ) * conj w := by
  simp only [mParam, Fin.val_one, one_ne_zero, if_false, modelCentre, modelRadius]
  norm_num
lemma m1P0 (δ : ℝ) (w : ℂ) : mParam 1 δ 0 w = ((1 - δ : ℝ) : ℂ) * w := by simp [mParam]
lemma fr2_0 : finRotate 2 0 = 1 := by decide
lemma fr2_1 : finRotate 2 1 = 0 := by decide
lemma fr1_0 : finRotate 1 0 = 0 := by decide

lemma seam2_0 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    seamOff 2 0 0 t ∈ modelSurface 2 ∧ 0 ≤ (seamOff 2 0 0 t).im := by
  have hπ := Real.pi_pos
  rw [mem_model2]
  by_cases h1 : t ≤ 1 / 3
  · have e : seamOff 2 0 0 t = ((1 : ℝ) : ℂ) * (Circle.exp (π / 2 + 3 * t * (π - π / 2)) : ℂ) := by
      simp only [seamOff, if_pos h1, m2P0, Fin.val_zero, if_true]; norm_num
    rw [e, out_norm _ _ zero_le_one, out_im]
    refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
    rw [one_mul]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
  · by_cases h2 : t ≤ 2 / 3
    · have e : seamOff 2 0 0 t = ((-1 + (3 * t - 1) * (3 / 4) : ℝ) : ℂ) := by
        simp only [seamOff, if_neg h1, if_pos h2, fr2_0, m2P0, m2P1, Fin.val_zero, if_true,
          Fin.val_one, one_ne_zero, if_false, exp_pi, exp_neg_pi]
        simp only [map_neg, map_one]
        push_cast
        ring
      have h1' : 1 / 3 < t := not_le.1 h1
      rw [e, real_norm, Complex.ofReal_im, abs_of_nonpos (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, le_rfl⟩
    · have h2' : 2 / 3 < t := not_le.1 h2
      have e : seamOff 2 0 0 t = ((0 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) *
          conj (Circle.exp (-π + (3 * t - 2) * (-(π / 2) - -π)) : ℂ) := by
        simp only [seamOff, if_neg h1, if_neg h2, fr2_0, m2P1, Fin.val_one, one_ne_zero, if_false]
        norm_num
      have hn : ‖((0 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) *
          conj (Circle.exp (-π + (3 * t - 2) * (-(π / 2) - -π)) : ℂ)‖ = 1 / 4 := by
        have := hole_norm ((0 : ℝ) : ℂ) (1 / 4) (-π + (3 * t - 2) * (-(π / 2) - -π)) (by norm_num)
        simpa using this
      rw [e, hn, hole_im]
      refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
      have : sin (-π + (3 * t - 2) * (-(π / 2) - -π)) ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)
      nlinarith

lemma seam2_1 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    seamOff 2 0 1 t ∈ modelSurface 2 ∧ 0 ≤ (seamOff 2 0 1 t).re := by
  have hπ := Real.pi_pos
  rw [mem_model2]
  by_cases h1 : t ≤ 1 / 3
  · have e : seamOff 2 0 1 t = ((0 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) *
        conj (Circle.exp (π / 2 + 3 * t * (0 - π / 2)) : ℂ) := by
      simp only [seamOff, if_pos h1, m2P1, Fin.val_one, one_ne_zero, if_false]
      norm_num
    have hn : ‖((0 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) *
        conj (Circle.exp (π / 2 + 3 * t * (0 - π / 2)) : ℂ)‖ = 1 / 4 := by
      have := hole_norm ((0 : ℝ) : ℂ) (1 / 4) (π / 2 + 3 * t * (0 - π / 2)) (by norm_num)
      simpa using this
    rw [e, hn, hole_re]
    refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
    have : 0 ≤ cos (π / 2 + 3 * t * (0 - π / 2)) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
    nlinarith
  · by_cases h2 : t ≤ 2 / 3
    · have e : seamOff 2 0 1 t = ((1 / 4 + (3 * t - 1) * (3 / 4) : ℝ) : ℂ) := by
        simp only [seamOff, if_neg h1, if_pos h2, fr2_1, m2P0, m2P1, Fin.val_zero, if_true,
          Fin.val_one, one_ne_zero, if_false, exp_zero']
        simp only [map_one]
        push_cast
        ring
      have h1' : 1 / 3 < t := not_le.1 h1
      rw [e, real_norm, Complex.ofReal_re, abs_of_nonneg (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · have h2' : 2 / 3 < t := not_le.1 h2
      have e : seamOff 2 0 1 t = ((1 : ℝ) : ℂ) * (Circle.exp (0 + (3 * t - 2) * (-(π / 2) - 0)) : ℂ) := by
        simp only [seamOff, if_neg h1, if_neg h2, fr2_1, m2P0, Fin.val_zero, if_true]; norm_num
      rw [e, out_norm _ _ zero_le_one, out_re, one_mul]
      exact ⟨⟨le_rfl, by norm_num⟩,
        Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)⟩

lemma seam1_0 (t : ℝ) : seamOff 1 0 0 t ∈ modelSurface 1 := by
  rw [mem_model1]
  by_cases h1 : t ≤ 1 / 3
  · have e : seamOff 1 0 0 t = ((1 : ℝ) : ℂ) * (Circle.exp (π / 2 + 3 * t * (π - π / 2)) : ℂ) := by
      simp only [seamOff, if_pos h1, m1P0, Fin.val_zero, if_true]; norm_num
    rw [e, out_norm _ _ zero_le_one]
  · by_cases h2 : t ≤ 2 / 3
    · have e : seamOff 1 0 0 t = ((-1 + (3 * t - 1) * 2 : ℝ) : ℂ) := by
        simp only [seamOff, if_neg h1, if_pos h2, fr1_0, m1P0, Fin.val_zero, if_true, exp_pi, exp_zero']
        push_cast
        ring
      have h1' : 1 / 3 < t := not_le.1 h1
      rw [e, real_norm, abs_le]
      constructor <;> linarith
    · have e : seamOff 1 0 0 t = ((1 : ℝ) : ℂ) * (Circle.exp (0 + (3 * t - 2) * (-(π / 2) - 0)) : ℂ) := by
        simp only [seamOff, if_neg h1, if_neg h2, fr1_0, m1P0, Fin.val_zero, if_true]; norm_num
      rw [e, out_norm _ _ zero_le_one]

end Cap

end

noncomputable section
open Set Topology ModularFunctor ComplexConjugate Real

namespace Cap

def mseam3 (δ : ℝ) (hδ : 0 ≤ δ ∧ δ ≤ 1 / 12) (j : Fin 3) : C(unitInterval, modelSurface 3) :=
  ⟨fun t => ⟨seamOff 3 δ j t, seam_mem hδ.1 hδ.2 t.2.1 t.2.2 j⟩,
    ((seamOff_cont 3 j).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩

lemma kp_ok : (0 : ℝ) ≤ kp ∧ kp ≤ 1 / 12 := by norm_num [kp]

def seamP (j : Fin 3) : C(unitInterval, XP) :=
  ⟨fun t => chartP.symm (mseam3 kp kp_ok j t), chartP.symm.continuous.comp (mseam3 kp kp_ok j).continuous⟩

lemma chartP_seamP (j : Fin 3) (t : unitInterval) : (chartP (seamP j t) : ℂ) = seamOff 3 kp j t := by
  show (chartP (chartP.symm (mseam3 kp kp_ok j t)) : ℂ) = _
  rw [Homeomorph.apply_symm_apply]; rfl

lemma seamP_inj (j : Fin 3) : Function.Injective (seamP j) := by
  intro t t' h
  have h' : seamOff 3 kp j t = seamOff 3 kp j t' := by
    rw [← chartP_seamP, ← chartP_seamP, h]
  exact Subtype.ext (seam_inj j t.2.1 t.2.2 t'.2.1 t'.2.2 h')

lemma mp3_0 (w : ℂ) : modelParam 3 0 w = w := by simp [modelParam]
lemma mp3_1 (w : ℂ) : modelParam 3 1 w = c1 + ((1 / 6 : ℝ) : ℂ) * conj w := by
  rw [← mParam_zero, mParam1]; norm_num
lemma mp3_2 (w : ℂ) : modelParam 3 2 w = c2 + ((1 / 6 : ℝ) : ℂ) * conj w := by
  rw [← mParam_zero, mParam2]; norm_num

lemma unit_cases (t : unitInterval) (h : ¬ (t = 0 ∨ t = 1)) : 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  rw [not_or] at h
  constructor
  · rcases t.2.1.lt_or_eq with h' | h'
    · exact h'
    · exact absurd (Subtype.ext h'.symm) h.1
  · rcases t.2.2.lt_or_eq with h' | h'
    · exact h'
    · exact absurd (Subtype.ext h') h.2

def seamsP : stdP.Seams where
  angle := π / 2
  angle_mem := ⟨by positivity, by linarith [Real.pi_pos]⟩
  seam := seamP
  isEmbedding j := ((seamP j).continuous.isClosedEmbedding (seamP_inj j)).isEmbedding
  seam_zero j := by
    apply chartP.injective
    apply Subtype.ext
    rw [chartP_seamP]
    have := stdP.chart_param j (stdP.circle.symm (Circle.exp (π / 2)))
    rw [Equiv.apply_symm_apply] at this
    rw [Set.Icc.coe_zero, seamOff_at_zero]
    exact this.symm
  seam_one j := by
    apply chartP.injective
    apply Subtype.ext
    rw [chartP_seamP]
    have := stdP.chart_param (finRotate 3 j) (stdP.circle.symm (Circle.exp (-(π / 2))))
    rw [Equiv.apply_symm_apply] at this
    rw [Set.Icc.coe_one, seamOff_at_one]
    exact this.symm
  seam_interior j t i s h := by
    by_contra hne
    obtain ⟨h0, h1⟩ := unit_cases t hne
    obtain ⟨s1, s2, s3⟩ := seam_strict j h0 h1
    have hz : seamOff 3 kp j t = modelParam 3 i (circleEquiv s : ℂ) := by
      rw [← chartP_seamP, h]
      exact stdP.chart_param i s
    have hw : ‖(circleEquiv s : ℂ)‖ = 1 := Circle.norm_coe _
    fin_cases i
    · rw [hz] at s1
      have : modelParam 3 0 (circleEquiv s : ℂ) = (circleEquiv s : ℂ) := mp3_0 _
      rw [show modelParam 3 ((fun i => i) ⟨0, by omega⟩) (circleEquiv s : ℂ) = (circleEquiv s : ℂ) from this, hw] at s1
      exact lt_irrefl _ s1
    · rw [hz] at s2
      rw [show modelParam 3 ((fun i => i) ⟨1, by omega⟩) (circleEquiv s : ℂ) = _ from mp3_1 _,
        add_sub_cancel_left, norm_mul, Complex.norm_conj, hw, Complex.norm_real] at s2
      norm_num at s2
    · rw [hz] at s3
      rw [show modelParam 3 ((fun i => i) ⟨2, by omega⟩) (circleEquiv s : ℂ) = _ from mp3_2 _,
        add_sub_cancel_left, norm_mul, Complex.norm_conj, hw, Complex.norm_real] at s3
      norm_num at s3
  pairwise_disjoint := by
    intro j k hjk
    refine Set.disjoint_left.2 ?_
    rintro x ⟨t, rfl⟩ ⟨t', ht'⟩
    have h : seamOff 3 kp k t' = seamOff 3 kp j t := by
      rw [← chartP_seamP, ← chartP_seamP]; exact congrArg (fun y => (chartP y : ℂ)) ht'
    have i0 := inv0 t.2.1 t.2.2; have i1 := inv1 t.2.1 t.2.2; have i2 := inv2 t.2.1 t.2.2
    have i0' := inv0 t'.2.1 t'.2.2; have i1' := inv1 t'.2.1 t'.2.2; have i2' := inv2 t'.2.1 t'.2.2
    fin_cases j <;> fin_cases k
    · exact hjk rfl
    · exact inv01 i0 (h ▸ i1')
    · exact inv02 i0 (h ▸ i2')
    · exact inv01 (h ▸ i0') i1
    · exact hjk rfl
    · exact inv12 i1 (h ▸ i2')
    · exact inv02 (h ▸ i0') i2
    · exact inv12 (h ▸ i1') i2
    · exact hjk rfl
  homotopic_modelSeam j := by
    have h00 : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 / 12 := by norm_num
    refine ⟨⟨mseam3 0 h00 j, ?_, ?_⟩, fun t => seamOff_zero 3 j t, ?_⟩
    · apply Subtype.ext
      show seamOff 3 0 j ((0 : unitInterval) : ℝ) = (chartP (seamP j 0) : ℂ)
      rw [chartP_seamP, Set.Icc.coe_zero, seamOff_at_zero, seamOff_at_zero]
    · apply Subtype.ext
      show seamOff 3 0 j ((1 : unitInterval) : ℝ) = (chartP (seamP j 1) : ℂ)
      rw [chartP_seamP, Set.Icc.coe_one, seamOff_at_one, seamOff_at_one]
    · have hk : ∀ s : unitInterval, 0 ≤ (1 - (s : ℝ)) * kp ∧ (1 - (s : ℝ)) * kp ≤ 1 / 12 := by
        intro s
        have := s.2.1; have := s.2.2
        constructor
        · exact mul_nonneg (by linarith) kp_ok.1
        · have : (1 - (s : ℝ)) * kp ≤ 1 * kp := mul_le_mul_of_nonneg_right (by linarith) kp_ok.1
          linarith [kp_ok.2]
      refine ⟨⟨⟨⟨fun st => ⟨seamOff 3 ((1 - (st.1 : ℝ)) * kp) j st.2,
        seam_mem (hk st.1).1 (hk st.1).2 st.2.2.1 st.2.2.2 j⟩, ?_⟩, fun t => ?_, fun t => ?_⟩,
        fun s t ht => ?_⟩⟩
      · refine Continuous.subtype_mk ?_ _
        exact (seamOff_cont 3 j).comp (((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).mul continuous_const).prodMk
            (continuous_subtype_val.comp continuous_snd))
      · apply Subtype.ext
        show seamOff 3 ((1 - ((0 : unitInterval) : ℝ)) * kp) j t = (chartP (seamP j t) : ℂ)
        rw [chartP_seamP, Set.Icc.coe_zero, sub_zero, one_mul]
      · apply Subtype.ext
        show seamOff 3 ((1 - ((1 : unitInterval) : ℝ)) * kp) j t = seamOff 3 0 j t
        rw [Set.Icc.coe_one, sub_self, zero_mul]
      · apply Subtype.ext
        show seamOff 3 ((1 - (s : ℝ)) * kp) j t = (chartP (seamP j t) : ℂ)
        rw [chartP_seamP]
        rcases ht with rfl | ht
        · rw [Set.Icc.coe_zero, seamOff_at_zero, seamOff_at_zero]
        · rw [Set.mem_singleton_iff] at ht; subst ht
          rw [Set.Icc.coe_one, seamOff_at_one, seamOff_at_one]

end Cap

end

noncomputable section
open Set Topology ModularFunctor ComplexConjugate Real

namespace Cap

lemma mseamD_mem (t : unitInterval) :
    ((1 - 2 * (t : ℝ) : ℝ) : ℂ) * Complex.I ∈ modelSurface 1 := by
  rw [mem_model1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [t.2.1, t.2.2]

def mseamD : C(unitInterval, modelSurface 1) :=
  ⟨fun t => ⟨((1 - 2 * (t : ℝ) : ℝ) : ℂ) * Complex.I, mseamD_mem t⟩,
    Continuous.subtype_mk (by fun_prop) mseamD_mem⟩

def seamD : C(unitInterval, XD) :=
  ⟨fun t => chartD.symm (mseamD t), chartD.symm.continuous.comp mseamD.continuous⟩

lemma chartD_seamD (t : unitInterval) :
    (chartD (seamD t) : ℂ) = ((1 - 2 * (t : ℝ) : ℝ) : ℂ) * Complex.I := by
  show (chartD (chartD.symm (mseamD t)) : ℂ) = _
  rw [Homeomorph.apply_symm_apply]; rfl

lemma seamD_inj : Function.Injective seamD := by
  intro t t' h
  have h' := congrArg (fun y => (chartD y : ℂ).im) h
  simp only [chartD_seamD] at h'
  simp at h'
  exact Subtype.ext h'

lemma exp_half_pi : ((Circle.exp (π / 2) : Circle) : ℂ) = Complex.I := by
  apply Complex.ext
  · rw [exp_re]; simp
  · rw [exp_im]; simp

lemma exp_neg_half_pi : ((Circle.exp (-(π / 2)) : Circle) : ℂ) = -Complex.I := by
  apply Complex.ext
  · rw [exp_re]; simp
  · rw [exp_im]; simp

lemma mp1 (j : Fin 1) (w : ℂ) : modelParam 1 j w = w := by
  simp [modelParam]

def seamsD : stdD.Seams where
  angle := π / 2
  angle_mem := ⟨by positivity, by linarith [Real.pi_pos]⟩
  seam := fun _ => seamD
  isEmbedding _ := (seamD.continuous.isClosedEmbedding seamD_inj).isEmbedding
  seam_zero j := by
    apply chartD.injective
    apply Subtype.ext
    rw [chartD_seamD]
    have := stdD.chart_param j (stdD.circle.symm (Circle.exp (π / 2)))
    rw [Equiv.apply_symm_apply, mp1, exp_half_pi] at this
    rw [Set.Icc.coe_zero]
    simp only [mul_zero, sub_zero, Complex.ofReal_one, one_mul]
    exact this.symm
  seam_one j := by
    apply chartD.injective
    apply Subtype.ext
    rw [chartD_seamD]
    have := stdD.chart_param (finRotate 1 j) (stdD.circle.symm (Circle.exp (-(π / 2))))
    rw [Equiv.apply_symm_apply, mp1, exp_neg_half_pi] at this
    rw [Set.Icc.coe_one]
    rw [this]
    push_cast
    ring
  seam_interior j t i s h := by
    by_contra hne
    obtain ⟨h0, h1⟩ := unit_cases t hne
    have hz : ((1 - 2 * (t : ℝ) : ℝ) : ℂ) * Complex.I = (circleEquiv s : ℂ) := by
      rw [← chartD_seamD, h]
      have := stdD.chart_param i s
      rw [mp1] at this
      exact this
    have hn := congrArg norm hz
    rw [Circle.norm_coe, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hn
    have : |1 - 2 * (t : ℝ)| < 1 := by rw [abs_lt]; constructor <;> linarith
    linarith
  pairwise_disjoint := fun j k h => absurd (Subsingleton.elim j k) h
  homotopic_modelSeam j := by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have hsrc : seamOff 1 0 0 ((0 : unitInterval) : ℝ) = (chartD (seamD 0) : ℂ) := by
      rw [chartD_seamD, Set.Icc.coe_zero, seamOff_at_zero, mp1, exp_half_pi]; simp
    have htgt : seamOff 1 0 0 ((1 : unitInterval) : ℝ) = (chartD (seamD 1) : ℂ) := by
      rw [chartD_seamD, Set.Icc.coe_one, seamOff_at_one, mp1, exp_neg_half_pi]
      push_cast; ring
    refine ⟨⟨⟨fun t => ⟨seamOff 1 0 0 t, seam1_0 t⟩, ?_⟩, Subtype.ext hsrc, Subtype.ext htgt⟩,
      fun t => seamOff_zero 1 0 t, homotopic_disk _ _⟩
    exact ((seamOff_cont 1 0).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

end Cap

end

noncomputable section
open Set Topology ModularFunctor ComplexConjugate Real

namespace Cap

lemma J1c_param (c : Fin 3) (s : stdPLCircle) : J1c (SP.param c s) = SW.param (Sum.inl c) s := by
  apply Subtype.ext
  rw [J1c_coe, SP_param_coe, SW_param_coe, pushL_Pm]
  congr 1
  fin_cases c <;> rfl

lemma J2c_param (s : stdPLCircle) : J2c (SD.param 0 s) = SW.param (Sum.inr 0) s := by
  apply Subtype.ext
  rw [J2c_coe, SD_param_coe, SW_param_coe, pushL_Pm]
  rfl

lemma Ic_param (c : Fin 2) (s : stdPLCircle) : Ic (SP.param (Fin.castSucc c) s) = SA.param c s := by
  apply Subtype.ext
  rw [Ic_coe, SP_param_coe, SA_param_coe]
  fin_cases c <;> rfl

lemma Kc_param (s : stdPLCircle) : Kc (SD.param 0 (stdPLCircle.reflect s)) = Ic (SP.param 2 s) := by
  apply Subtype.ext
  rw [Kc_coe, SD_param_coe, Ic_coe, SP_param_coe, pushL_Pm]
  show Pm (kap ∘ circD 0) (stdPLCircle.reflectLinear s) = _
  rw [stdPLCircle.reflectLinear_apply, Pm_swap]
  rfl

lemma Ic_eq_Kc (x : XP) (d : XD) (h : Ic x = Kc d) :
    ∃ s : stdPLCircle, x = SP.param 2 s ∧ d = SD.param 0 (stdPLCircle.reflect s) := by
  obtain ⟨i, hi, s, t, hst, h1, h2⟩ := glue_rel x d h
  rcases tauW_cases i hi.1 with rfl | rfl
  · rw [tauW_l] at h2
    have ht : t = stdPLCircle.reflect s :=
      Subtype.ext (by rw [hst]; exact (stdPLCircle.reflectLinear_apply _).symm)
    refine ⟨s, J1c_inj (by rw [J1c_param]; exact h1), J2c_inj ?_⟩
    rw [J2c_param, ← ht]
    exact h2
  · exfalso
    rw [← J2c_param] at h1
    exact J1_ne_J2 _ _ h1

lemma reflect_symm (θ : ℝ) :
    stdPLCircle.reflect (circleEquiv.symm (Circle.exp (-θ))) = circleEquiv.symm (Circle.exp θ) := by
  apply circleEquiv.injective
  apply Circle.ext
  rw [circle_reflect', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply Complex.ext
  · rw [Complex.conj_re, exp_re, exp_re, Real.cos_neg]
  · rw [Complex.conj_im, exp_im, exp_im, Real.sin_neg, neg_neg]

lemma trans_inj {X : Type} [TopologicalSpace X] {a b c : X} (p : Path a b) (q : Path b c)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ y, y ∈ Set.range p → y ∈ Set.range q → y = b) : Function.Injective (p.trans q) := by
  intro t t' h
  rw [Path.trans_apply, Path.trans_apply] at h
  have key : ∀ (u u' : unitInterval) (hu : (u : ℝ) ≤ 1 / 2) (hu' : ¬ (u' : ℝ) ≤ 1 / 2),
      p ⟨2 * u, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨u.2.1, hu⟩⟩ =
        q ⟨2 * u' - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hu').le, u'.2.2⟩⟩ → False := by
    intro u u' hu hu' he
    have hb := hpq _ ⟨_, rfl⟩ ⟨_, he.symm⟩
    have h2 : q ⟨2 * u' - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hu').le, u'.2.2⟩⟩ = q 0 := by
      rw [← he, hb, q.source]
    have h3 := congrArg Subtype.val (hq h2)
    simp only [Set.Icc.coe_zero] at h3
    exact hu' (by linarith)
  by_cases h1 : (t : ℝ) ≤ 1 / 2 <;> by_cases h2 : (t' : ℝ) ≤ 1 / 2
  · rw [dif_pos h1, dif_pos h2] at h
    have := congrArg Subtype.val (hp h)
    simp only at this
    exact Subtype.ext (by linarith)
  · rw [dif_pos h1, dif_neg h2] at h
    exact absurd h (fun he => key t t' h1 h2 he)
  · rw [dif_neg h1, dif_pos h2] at h
    exact absurd h.symm (fun he => key t' t h2 h1 he)
  · rw [dif_neg h1, dif_neg h2] at h
    have := congrArg Subtype.val (hq h)
    simp only at this
    exact Subtype.ext (by linarith)

end Cap

end

noncomputable section
open Set Topology ModularFunctor ComplexConjugate Real

namespace Cap

lemma seamP_zero (j : Fin 3) : seamP j 0 = SP.param j (circleEquiv.symm (Circle.exp (π / 2))) :=
  seamsP.seam_zero j
lemma seamP_one (j : Fin 3) :
    seamP j 1 = SP.param (finRotate 3 j) (circleEquiv.symm (Circle.exp (-(π / 2)))) :=
  seamsP.seam_one j
lemma seamD_zero : seamD 0 = SD.param 0 (circleEquiv.symm (Circle.exp (π / 2))) :=
  seamsD.seam_zero 0
lemma seamD_one : seamD 1 = SD.param 0 (circleEquiv.symm (Circle.exp (-(π / 2)))) :=
  seamsD.seam_one 0

lemma SP_param_idx {c c' : Fin 3} {s s' : stdPLCircle} (h : SP.param c s = SP.param c' s') : c = c' := by
  by_contra hne
  exact Set.disjoint_left.1 (SP.param_disjoint hne) ⟨s, rfl⟩ ⟨s', h.symm⟩

lemma seamP_bdry (j : Fin 3) (u : unitInterval) (c : Fin 3) (s : stdPLCircle)
    (h : seamP j u = SP.param c s) : (u = 0 ∧ c = j) ∨ (u = 1 ∧ c = finRotate 3 j) := by
  rcases seamsP.seam_interior j u c s h with rfl | rfl
  · exact Or.inl ⟨rfl, (SP_param_idx ((seamP_zero j).symm.trans h)).symm⟩
  · exact Or.inr ⟨rfl, (SP_param_idx ((seamP_one j).symm.trans h)).symm⟩

lemma junction1 : Ic (seamP 1 1) = Kc (seamD 0) := by
  rw [seamP_one, fr1, seamD_zero]
  have := Kc_param (circleEquiv.symm (Circle.exp (-(π / 2))))
  rw [reflect_symm] at this
  exact this.symm

lemma junction2 : Kc (seamD 1) = Ic (seamP 2 0) := by
  rw [seamP_zero, seamD_one, ← Kc_param]
  congr 2
  have := reflect_symm (-(π / 2))
  rw [neg_neg] at this
  exact this.symm

def pathA : Path (Ic (seamP 1 0)) (Ic (seamP 1 1)) := ⟨Ic.comp (seamP 1), rfl, rfl⟩
def pathD : Path (Kc (seamD 0)) (Kc (seamD 1)) := ⟨Kc.comp seamD, rfl, rfl⟩
def pathC : Path (Ic (seamP 2 0)) (Ic (seamP 2 1)) := ⟨Ic.comp (seamP 2), rfl, rfl⟩

def pathA1 : Path (Ic (seamP 1 0)) (Ic (seamP 2 1)) :=
  (pathA.trans (pathD.cast junction1 rfl)).trans (pathC.cast junction2 rfl)

lemma range_pathA1 (y : XA) : y ∈ Set.range pathA1 ↔
    (∃ u, y = Ic (seamP 1 u)) ∨ (∃ u, y = Kc (seamD u)) ∨ (∃ u, y = Ic (seamP 2 u)) := by
  rw [pathA1, Path.trans_range, Path.trans_range]
  constructor
  · rintro ((⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩)
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr (Or.inl ⟨u, rfl⟩)
    · exact Or.inr (Or.inr ⟨u, rfl⟩)
  · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact Or.inl (Or.inl ⟨u, rfl⟩)
    · exact Or.inl (Or.inr ⟨u, rfl⟩)
    · exact Or.inr ⟨u, rfl⟩

lemma pathA1_inj : Function.Injective pathA1 := by
  have hA : Function.Injective pathA := fun t t' h => seamP_inj 1 (Ic_inj h)
  have hD : Function.Injective (pathD.cast junction1 rfl) := fun t t' h => seamD_inj (Kc_inj h)
  have hC : Function.Injective (pathC.cast junction2 rfl) := fun t t' h => seamP_inj 2 (Ic_inj h)
  refine trans_inj _ _ (trans_inj _ _ hA hD ?_) hC ?_
  · rintro y ⟨t, rfl⟩ ⟨t', ht'⟩
    obtain ⟨s, hs, -⟩ := Ic_eq_Kc (seamP 1 t) (seamD t') ht'.symm
    rcases seamP_bdry 1 t 2 s hs with ⟨-, h⟩ | ⟨rfl, -⟩
    · exact absurd h (by decide)
    · rfl
  · intro y hy ⟨t', ht'⟩
    rw [Path.trans_range] at hy
    rcases hy with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exfalso
      have h : seamP 2 t' = seamP 1 t := Ic_inj ht'
      exact Set.disjoint_left.1 (seamsP.pairwise_disjoint (show (1 : Fin 3) ≠ 2 by decide))
        ⟨t, rfl⟩ ⟨t', h⟩
    · obtain ⟨s, hs, -⟩ := Ic_eq_Kc (seamP 2 t') (seamD t) ht'
      rcases seamP_bdry 2 t' 2 s hs with ⟨rfl, -⟩ | ⟨-, h⟩
      · exact ht'.symm.trans junction2.symm
      · exact absurd h (by decide)

def seamA : Fin 2 → C(unitInterval, XA) := ![Ic.comp (seamP 0), pathA1.toContinuousMap]

lemma seamA0 (t : unitInterval) : seamA 0 t = Ic (seamP 0 t) := rfl
lemma seamA1 (t : unitInterval) : seamA 1 t = pathA1 t := rfl

lemma castSucc_ne_two (i : Fin 2) : Fin.castSucc i ≠ (2 : Fin 3) := by fin_cases i <;> decide

end Cap

end

noncomputable section
open Set Topology ModularFunctor ComplexConjugate Real

namespace Cap

lemma chartA_Ic (x : XP) : (chartA (Ic x) : ℂ) = cA (lam posP (x : E 9)) := by
  show cA (lam posP ((Ic x : XA) : E 9)) = _
  rw [Ic_coe]

lemma chartP_coe (x : XP) : (chartP x : ℂ) = cP (lam posP (x : E 9)) := rfl

lemma chartA_Kc (d : XD) : (chartA (Kc d) : ℂ) = cA (lam posP (pushL kap (d : E 3))) := rfl

lemma lam_kap (d : XD) : ‖lam posP (pushL kap (d : E 3)) - c2‖ ≤ 1 / 6 := by
  obtain ⟨σ, hσ, hd⟩ := (mem_canon_space _ _).1 d.2
  have h0 := hd.1
  have h1 := hd.2.1
  rw [Fin.sum_univ_three] at h1
  have hU : Ul posP (pushL kap (d : E 3)) = 3 * (d : E 3) 0 + 2 * (d : E 3) 1 + (d : E 3) 2 := by
    rw [pushL_apply, map_sum, Fin.sum_univ_three]
    simp only [map_smul, Ul_bv, smul_eq_mul]
    have e0 : kap 0 = 6 := rfl
    have e1 : kap 1 = 7 := rfl
    have e2 : kap 2 = 8 := rfl
    rw [e0, e1, e2, posP_6, posP_7, posP_8]; push_cast; ring
  have hV : Vl posP (pushL kap (d : E 3)) = (d : E 3) 1 - (d : E 3) 2 := by
    rw [pushL_apply, map_sum, Fin.sum_univ_three]
    simp only [map_smul, Vl_bv, smul_eq_mul]
    have e0 : kap 0 = 6 := rfl
    have e1 : kap 1 = 7 := rfl
    have e2 : kap 2 = 8 := rfl
    rw [e0, e1, e2, posP_6, posP_7, posP_8]; push_cast; ring
  rw [lam, toC_sub_c2]
  refine le_trans (norm_le_Ng _) ?_
  rw [Ng_toC, hU, hV, div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 6)]
  have := h0 0; have := h0 1; have := h0 2
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

lemma arg_contOn : ContinuousOn Complex.arg {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
  intro z hz
  by_cases hs : z ∈ Complex.slitPlane
  · exact (Complex.continuousAt_arg hs).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    have hre : z.re < 0 := by
      rcases hs.1.lt_or_eq with h | h
      · exact h
      · exact absurd (Complex.ext h hs.2) hz.2
    exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hre hs.2).mono (fun w hw => hw.1)

lemma arg_contOn_slit : ContinuousOn Complex.arg Complex.slitPlane :=
  fun _ hz => (Complex.continuousAt_arg hz).continuousWithinAt

lemma ne_zero_of_mem2 {z : ℂ} (h : z ∈ modelSurface 2) : z ≠ 0 := by
  rintro rfl
  have := ((mem_model2 _).1 h).2
  rw [norm_zero] at this
  linarith

lemma slit_of_re {z : ℂ} (h : z ∈ modelSurface 2) (hre : 0 ≤ z.re) : z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hre.lt_or_eq with h' | h'
  · exact Or.inl h'
  · right
    intro him
    exact ne_zero_of_mem2 h (Complex.ext h'.symm him)

lemma seamA_zero (j : Fin 2) : seamA j 0 = SA.param j (circleEquiv.symm (Circle.exp (π / 2))) := by
  fin_cases j
  · show Ic (seamP 0 0) = _
    rw [seamP_zero]; exact Ic_param 0 _
  · show pathA1 0 = _
    rw [pathA1.source, seamP_zero]; exact Ic_param 1 _

lemma seamA_one (j : Fin 2) :
    seamA j 1 = SA.param (finRotate 2 j) (circleEquiv.symm (Circle.exp (-(π / 2)))) := by
  fin_cases j
  · show Ic (seamP 0 1) = _
    rw [seamP_one, fr0]; exact Ic_param 1 _
  · show pathA1 1 = _
    rw [pathA1.target, seamP_one, fr2]; exact Ic_param 0 _

lemma chartA_seamA_zero (j : Fin 2) : (chartA (seamA j 0) : ℂ) = seamOff 2 0 j ((0 : unitInterval) : ℝ) := by
  rw [seamA_zero, Set.Icc.coe_zero, seamOff_at_zero]
  have := stdA.chart_param j (circleEquiv.symm (Circle.exp (π / 2)))
  rw [Equiv.apply_symm_apply] at this
  exact this

lemma chartA_seamA_one (j : Fin 2) : (chartA (seamA j 1) : ℂ) = seamOff 2 0 j ((1 : unitInterval) : ℝ) := by
  rw [seamA_one, Set.Icc.coe_one, seamOff_at_one]
  have := stdA.chart_param (finRotate 2 j) (circleEquiv.symm (Circle.exp (-(π / 2))))
  rw [Equiv.apply_symm_apply] at this
  exact this

lemma seamA0_im (t : unitInterval) : 0 ≤ (chartA (seamA 0 t) : ℂ).im := by
  rw [seamA0, chartA_Ic]
  apply cA_im_nonneg
  rw [← chartP_coe, chartP_seamP]
  exact (inv0 t.2.1 t.2.2).1

lemma seamA1_slit (t : unitInterval) : (chartA (seamA 1 t) : ℂ) ∈ Complex.slitPlane := by
  rw [seamA1]
  rcases (range_pathA1 _).1 ⟨t, rfl⟩ with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
  · rw [hu, chartA_Ic]
    apply cA_slit
    rw [← chartP_coe, chartP_seamP]
    rcases (inv1 u.2.1 u.2.2).2.2.2.1 with h | h
    · exact Or.inr h
    · exact Or.inl h.ne
  · rw [hu, chartA_Kc]
    exact cA_ball _ (lam_kap _)
  · rw [hu, chartA_Ic]
    apply cA_slit
    rw [← chartP_coe, chartP_seamP]
    right
    linarith [(inv2 u.2.1 u.2.2).2.1]

end Cap

end

noncomputable section
open Set Topology ModularFunctor ComplexConjugate Real

namespace Cap

lemma seamA_inj (j : Fin 2) : Function.Injective (seamA j) := by
  fin_cases j
  · exact fun t t' h => seamP_inj 0 (Ic_inj h)
  · exact pathA1_inj

lemma seamA_interior (j : Fin 2) (t : unitInterval) (i : Fin 2) (s : stdPLCircle)
    (h : seamA j t = SA.param i s) : t = 0 ∨ t = 1 := by
  rw [← Ic_param] at h
  fin_cases j
  · exact seamsP.seam_interior 0 t _ s (Ic_inj h)
  · have h' : pathA1 t = Ic (SP.param (Fin.castSucc i) s) := h
    rcases (range_pathA1 _).1 ⟨t, h'⟩ with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
    · rcases seamP_bdry 1 u _ s (Ic_inj hu).symm with ⟨rfl, -⟩ | ⟨-, hc⟩
      · left
        exact pathA1_inj (h'.trans (hu.trans pathA1.source.symm))
      · rw [fr1] at hc; exact absurd hc (castSucc_ne_two i)
    · obtain ⟨s', hs', -⟩ := Ic_eq_Kc _ _ hu
      exact absurd (SP_param_idx hs') (castSucc_ne_two i)
    · rcases seamP_bdry 2 u _ s (Ic_inj hu).symm with ⟨-, hc⟩ | ⟨rfl, -⟩
      · exact absurd hc (castSucc_ne_two i)
      · right
        exact pathA1_inj (h'.trans (hu.trans pathA1.target.symm))

lemma seamA_disj (t t' : unitInterval) (h : seamA 0 t = seamA 1 t') : False := by
  have h' : Ic (seamP 0 t) = pathA1 t' := h
  rcases (range_pathA1 _).1 ⟨t', h'.symm⟩ with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
  · exact Set.disjoint_left.1 (seamsP.pairwise_disjoint (show (0 : Fin 3) ≠ 1 by decide))
      ⟨t, rfl⟩ ⟨u, (Ic_inj hu).symm⟩
  · obtain ⟨s', hs', -⟩ := Ic_eq_Kc _ _ hu
    rcases seamP_bdry 0 t 2 s' hs' with ⟨-, hc⟩ | ⟨-, hc⟩
    · exact absurd hc (by decide)
    · rw [fr0] at hc; exact absurd hc (by decide)
  · exact Set.disjoint_left.1 (seamsP.pairwise_disjoint (show (0 : Fin 3) ≠ 2 by decide))
      ⟨t, rfl⟩ ⟨u, (Ic_inj hu).symm⟩

def seamsA : stdA.Seams where
  angle := π / 2
  angle_mem := ⟨by positivity, by linarith [Real.pi_pos]⟩
  seam := seamA
  isEmbedding j := ((seamA j).continuous.isClosedEmbedding (seamA_inj j)).isEmbedding
  seam_zero := seamA_zero
  seam_one := seamA_one
  seam_interior := seamA_interior
  pairwise_disjoint := by
    intro j k hjk
    refine Set.disjoint_left.2 ?_
    rintro x ⟨t, rfl⟩ ⟨t', ht'⟩
    fin_cases j <;> fin_cases k
    · exact hjk rfl
    · exact seamA_disj t t' ht'.symm
    · exact seamA_disj t' t ht'
    · exact hjk rfl
  homotopic_modelSeam j := by
    have hcont : Continuous fun t : unitInterval => seamOff 2 0 j t :=
      (seamOff_cont 2 j).comp (continuous_const.prodMk continuous_subtype_val)
    fin_cases j
    · refine ⟨⟨⟨fun t => ⟨seamOff 2 0 0 t, (seam2_0 t.2.1 t.2.2).1⟩, hcont.subtype_mk _⟩,
        Subtype.ext (chartA_seamA_zero 0).symm, Subtype.ext (chartA_seamA_one 0).symm⟩,
        fun t => seamOff_zero 2 0 t, ?_⟩
      refine homotopic_of_arg _ arg_contOn _ _ (fun t => ?_) (fun t => ?_)
      · exact ⟨seamA0_im t, ne_zero_of_mem2 (chartA (seamA 0 t)).2⟩
      · exact ⟨(seam2_0 t.2.1 t.2.2).2, ne_zero_of_mem2 (seam2_0 t.2.1 t.2.2).1⟩
    · refine ⟨⟨⟨fun t => ⟨seamOff 2 0 1 t, (seam2_1 t.2.1 t.2.2).1⟩, hcont.subtype_mk _⟩,
        Subtype.ext (chartA_seamA_zero 1).symm,
        Subtype.ext (chartA_seamA_one 1).symm⟩,
        fun t => seamOff_zero 2 1 t, ?_⟩
      refine homotopic_of_arg _ arg_contOn_slit _ _ (fun t => ?_) (fun t => ?_)
      · exact seamA1_slit t
      · exact slit_of_re (seam2_1 t.2.1 t.2.2).1 (seam2_1 t.2.1 t.2.2).2

end Cap

end

noncomputable section
open Set Topology ModularFunctor ComplexConjugate Real

namespace Cap

lemma homeo_surj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Function.Surjective (realH1MapHomeomorph e) := by
  have h := realH1MapHomeomorph_trans e.symm e
  have e' : e.symm.trans e = Homeomorph.refl Y := by ext y; simp
  rw [e', realH1MapHomeomorph_refl] at h
  intro y
  exact ⟨realH1MapHomeomorph e.symm y, by rw [← LinearMap.comp_apply, ← h]; rfl⟩

lemma cA_eq_cP_of_norm (w : ℂ) (h : ‖cP w‖ = 1) : cA w = cP w := by
  set w' := Fh c2 (1 / 6) w with hw'
  set v := Fh c1 (1 / 6) w' with hv
  have hFo : ‖Fo v‖ = 1 := h
  have hv23 : 2 / 3 < ‖v‖ := by
    by_contra hc
    rw [Fo_near (not_lt.1 hc)] at hFo
    linarith
  have hvw' : v = w' := by
    apply Fh_far
    by_contra hc
    have h1 := Fh_near (c := c1) r6 (lt_of_not_ge hc)
    have h2 := (tri_c1 (Fh c1 (1 / 6) w')).1
    rw [← hv] at h1 h2
    linarith
  have hw'w : w' = w := by
    apply Fh_far
    by_contra hc
    have h1 := Fh_near (c := c2) r6 (lt_of_not_ge hc)
    have h2 := (tri_c2 (Fh c2 (1 / 6) w)).1
    rw [← hw'] at h1 h2
    rw [hvw'] at hv23
    linarith
  have hcP : cP w = Fo w := by
    show Fo v = Fo w
    rw [hvw', hw'w]
  have hFh : Fh c1 (1 / 6) w = w := by
    have h3 : Fh c1 (1 / 6) w' = w := hv.symm.trans (hvw'.trans hw'w)
    rwa [hw'w] at h3
  rw [hcP] at h ⊢
  show FS (Esl (Fo (Fh c1 (1 / 6) w))) = Fo w
  rw [hFh, Esl_far (by rw [h]), FS_far (by rw [h]; norm_num)]

lemma unit_mem3 {u : ℂ} (h : ‖u‖ = 1) : u ∈ modelSurface 3 := by
  rw [mem_model3]
  have h1 := (tri_c1 u).1; have h2 := (tri_c2 u).1
  exact ⟨h.le, by linarith, by linarith⟩

lemma norm_pos2 (z : modelSurface 2) : 0 < ‖(z : ℂ)‖ := by
  have := ((mem_model2 _).1 z.2).2
  linarith

/-- the deformation `h_t(z) = ((1 - t)/|z| + t) z` of the annulus -/
def hdef (t : ℝ) (z : ℂ) : ℂ := ((1 - t) / ‖z‖ + t) • z

lemma hdef_norm {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ} (hz : 0 < ‖z‖) :
    ‖hdef t z‖ = (1 - t) + t * ‖z‖ := by
  rw [hdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

lemma hdef_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (z : modelSurface 2) :
    hdef t z ∈ modelSurface 2 := by
  obtain ⟨h1, h2⟩ := (mem_model2 _).1 z.2
  rw [mem_model2, hdef_norm ht0 ht1 (norm_pos2 z)]
  constructor <;> nlinarith

def uOf (z : modelSurface 2) : modelSurface 3 :=
  ⟨hdef 0 z, unit_mem3 (by rw [hdef_norm le_rfl zero_le_one (norm_pos2 z)]; ring)⟩

lemma hdef_cont : Continuous fun p : ℝ × modelSurface 2 => hdef p.1 (p.2 : ℂ) := by
  unfold hdef
  have h1 : Continuous fun p : ℝ × modelSurface 2 => ‖(p.2 : ℂ)‖ :=
    continuous_norm.comp (continuous_subtype_val.comp continuous_snd)
  exact (((continuous_const.sub continuous_fst).div h1 (fun p => (norm_pos2 p.2).ne')).add
    continuous_fst).smul (continuous_subtype_val.comp continuous_snd)

def rhoA : C(XA, XP) :=
  ⟨fun x => chartP.symm (uOf (chartA x)), chartP.symm.continuous.comp
    ((Continuous.subtype_mk (hdef_cont.comp (continuous_const.prodMk chartA.continuous)) _))⟩

def sigmaA : C(XA, XW) := J1c.comp rhoA

lemma Qc_sigma (x : XA) : (chartA (Qc (sigmaA x)) : ℂ) = hdef 0 (chartA x : ℂ) := by
  show (chartA (Qc (J1c (rhoA x))) : ℂ) = _
  rw [Qc_J1c, chartA_Ic]
  have h1 : cP (lam posP ((rhoA x : XP) : E 9)) = hdef 0 (chartA x : ℂ) := by
    rw [← chartP_coe]
    show (chartP (chartP.symm (uOf (chartA x))) : ℂ) = _
    rw [Homeomorph.apply_symm_apply]; rfl
  rw [cA_eq_cP_of_norm _ (by rw [h1, hdef_norm le_rfl zero_le_one (norm_pos2 _)]; ring), h1]

def homA : ContinuousMap.Homotopy (Qc.comp sigmaA) (ContinuousMap.id XA) where
  toFun p := chartA.symm ⟨hdef (p.1 : ℝ) (chartA p.2 : ℂ), hdef_mem p.1.2.1 p.1.2.2 _⟩
  continuous_toFun := chartA.symm.continuous.comp (Continuous.subtype_mk (hdef_cont.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (chartA.continuous.comp continuous_snd))) _)
  map_zero_left x := by
    apply chartA.injective
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    show hdef ((0 : unitInterval) : ℝ) (chartA x : ℂ) = (chartA (Qc (sigmaA x)) : ℂ)
    rw [Qc_sigma, Set.Icc.coe_zero]
  map_one_left x := by
    apply chartA.injective
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    show hdef ((1 : unitInterval) : ℝ) (chartA x : ℂ) = (chartA x : ℂ)
    rw [Set.Icc.coe_one, hdef]; simp

theorem Qc_h1_surj : Function.Surjective (realH1Map Qc) := h1_surj_of_homotopy Qc sigmaA homA

theorem glue_h1_surj : Function.Surjective (realH1Map (SW.gluingMap tauW)) := by
  have e : SW.gluingMap tauW = (⟨gluH, gluH.continuous⟩ : C(XA, SW.GluedSpace tauW)).comp Qc := by
    ext w; exact (gluH_Qc w).symm
  rw [e, realH1Map_comp]
  exact (homeo_surj gluH).comp Qc_h1_surj

end Cap

end

noncomputable section
open Set Topology ModularFunctor ExtendedSurface

namespace Cap

lemma sg_of_bool {M N : ℕ} (f : Fin M → Fin N) (TL₁ : List (Fin M × Fin M × Fin M))
    (pz₁ : Fin M → ℤ × ℤ) (TL₂ : List (Fin N × Fin N × Fin N)) (pz₂ : Fin N → ℤ × ℤ)
    (h : ((List.finRange M).all fun i => (List.finRange M).all fun j => (List.finRange M).all fun k =>
      sgnB TL₁ pz₁ i j k != 1 || sgnB TL₂ pz₂ (f i) (f j) (f k) == 1) = true) :
    ∀ i j k, sgnB TL₁ pz₁ i j k = 1 → sgnB TL₂ pz₂ (f i) (f j) (f k) = 1 := by
  simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at h
  intro i j k hijk
  rcases h i j k with h' | h'
  · exact absurd hijk h'
  · exact h'

lemma sgJ1 : ∀ i j k, sgnB TP posP i j k = 1 → sgnB TW posW (j1 i) (j1 j) (j1 k) = 1 :=
  sg_of_bool j1 TP posP TW posW (by decide)
lemma sgJ2 : ∀ i j k, sgnB TD posD i j k = 1 → sgnB TW posW (j2 i) (j2 j) (j2 k) = 1 :=
  sg_of_bool j2 TD posD TW posW (by decide)
lemma sgQ : ∀ i j k, sgnB TW posW i j k = 1 → sgnB TA posP (qf i) (qf j) (qf k) = 1 :=
  sg_of_bool qf TW posW TA posP (by decide)

lemma orJ1 : IsOrientationPreserving SP SW J1c := orientPres_push j1 hJ1 sgJ1
lemma orJ2 : IsOrientationPreserving SD SW J2c := orientPres_push j2 hJ2 sgJ2

lemma split_param_inl (c : Fin 3) (t : stdPLCircle) :
    splitH (SW.param (Sum.inl c) t) = Sum.inl (SP.param c t) := by
  rw [← J1c_param, splitH_J1]

lemma split_param_inr (c : Fin 1) (t : stdPLCircle) :
    splitH (SW.param (Sum.inr c) t) = Sum.inr (SD.param c t) := by
  obtain rfl : c = 0 := Subsingleton.elim _ _
  rw [← J2c_param, splitH_J2]

theorem disjU (L : Type) [ModularFunctor.LabelSet L] (m : Fin 3 ⊕ Fin 1 → L) :
    LabeledExtendedSurface.IsDisjointUnionVia (L := L) ⟨SP, m ∘ (Equiv.refl (Fin 3 ⊕ Fin 1)) ∘ Sum.inl⟩
      ⟨SD, m ∘ (Equiv.refl (Fin 3 ⊕ Fin 1)) ∘ Sum.inr⟩ ⟨SW, m⟩ splitH := by
  refine ⟨⟨?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show (⊤ : Submodule ℝ (realH1 XW)).map (realH1MapHomeomorph splitH) =
      (⊤ : Submodule ℝ (realH1 XP)).map (realH1Map ⟨Sum.inl, continuous_inl⟩) ⊔
        (⊤ : Submodule ℝ (realH1 XD)).map (realH1Map ⟨Sum.inr, continuous_inr⟩)
    rw [Submodule.map_top, Submodule.map_top, Submodule.map_top,
      LinearMap.range_eq_top.2 (homeo_surj splitH), h1_sum (seamP 0 0) (seamD 0)]
  · exact orJ1
  · exact orJ2
  · rintro (c | c)
    · exact Or.inl ⟨c, split_param_inl c⟩
    · exact Or.inr ⟨c, split_param_inr c⟩
  · exact fun i => ⟨Sum.inl i, split_param_inl i⟩
  · exact fun i => ⟨Sum.inr i, split_param_inr i⟩
  · rintro (c | c) i h
    · have := (split_param_inl c (Vtx 0)).symm.trans (h (Vtx 0))
      rw [SP_param_idx (Sum.inl.inj this)]; rfl
    · have := (split_param_inr c (Vtx 0)).symm.trans (h (Vtx 0))
      exact absurd this (by simp)
  · rintro (c | c) i h
    · have := (split_param_inl c (Vtx 0)).symm.trans (h (Vtx 0))
      exact absurd this (by simp)
    · rw [Subsingleton.elim c i]; rfl

end Cap

end

noncomputable section
open Set Topology ModularFunctor ExtendedSurface

namespace Cap

lemma glu_param (j : Fin 2) (t : stdPLCircle) :
    gluH (SA.param j t) = SW.gluingMap tauW (SW.param (Sum.inl (Fin.castSucc j)) t) := by
  rw [← Ic_param, ← Qc_J1c, J1c_param, gluH_Qc]

lemma tau_fix (j : Fin 2) : tauW (Sum.inl (Fin.castSucc j)) = Sum.inl (Fin.castSucc j) := by
  by_contra h
  rcases tauW_cases _ h with h' | h'
  · exact castSucc_ne_two j (Sum.inl.inj h')
  · exact absurd h' (by simp)

lemma glu_idx (j : Fin 2) (i : Fin 3 ⊕ Fin 1) (t : stdPLCircle)
    (h : gluH (SA.param j t) = SW.gluingMap tauW (SW.param i t)) : i = Sum.inl (Fin.castSucc j) := by
  have h1 : Qc (SW.param i t) = SA.param j t := by
    rw [← gluH_symm_mk, ← h, Homeomorph.symm_apply_apply]
  rcases i with c | c
  · rw [← J1c_param, Qc_J1c, ← Ic_param] at h1
    rw [SP_param_idx (Ic_inj h1)]
  · exfalso
    obtain rfl : c = 0 := Subsingleton.elim _ _
    rw [← J2c_param, Qc_J2c, ← Ic_param] at h1
    obtain ⟨s, hs, -⟩ := Ic_eq_Kc _ _ h1.symm
    exact castSucc_ne_two j (SP_param_idx hs)

theorem gluVia : SW.IsGluingVia tauW SA gluH := by
  refine ⟨fun i => @Equiv.swap_apply_self _ (fun a b => Classical.propDecidable (a = b)) _ _ i, ?_,
    fun _ _ => rfl, ?_, fun j => ⟨_, tau_fix j, glu_param j⟩⟩
  · show (⊤ : Submodule ℝ (realH1 XA)).map (realH1MapHomeomorph gluH) =
      (⊤ : Submodule ℝ (realH1 XW)).map (realH1Map (SW.gluingMap tauW))
    rw [Submodule.map_top, Submodule.map_top, LinearMap.range_eq_top.2 (homeo_surj gluH),
      LinearMap.range_eq_top.2 glue_h1_surj]
  · intro c hsub _
    obtain ⟨c₀, hc₀, p, s, hs0, hs1, hcs⟩ := hsub
    have hmap : ((⟨gluH.symm, gluH.symm.continuous⟩ : C(SW.GluedSpace tauW, XA)).comp
        (SW.gluingMap tauW)) = Qc := ContinuousMap.ext fun w => rfl
    have hpos : SA.IsPositiveChart (Qc.comp c₀) := posChart_push qf hQ sgQ c₀ hc₀
    refine ⟨Qc.comp c₀, hpos, ?_⟩
    rw [hmap]
    obtain ⟨v, hv, hx⟩ := hpos
    have hinj : Function.Injective (Qc.comp c₀) := by
      have := posChart_inj (TA.map tri) posP v hv (fun x => ((Qc.comp c₀ x : XA) : E 9)) hx
      exact fun x y hxy => this (congrArg Subtype.val hxy)
    exact Relation.ReflTransGen.single (subchart_isotopy (Qc.comp c₀) hinj p s hs0 hs1 (Qc.comp c)
      (fun x y hy => congrArg Qc (hcs x y hy)))

instance lsBool : ModularFunctor.LabelSet Bool := ⟨id, fun _ => rfl, true, rfl⟩

def labW (a : Bool) : Fin 3 ⊕ Fin 1 → Bool :=
  Sum.elim (![a, ModularFunctor.LabelSet.dual a, ModularFunctor.LabelSet.one] ∘ stdP.numbering.symm)
    ((fun _ => ModularFunctor.LabelSet.one) ∘ stdD.numbering.symm)

lemma lab_eq (a : Bool) (j : Fin 2) :
    ![a, ModularFunctor.LabelSet.dual a] j = labW a (Sum.inl (Fin.castSucc j)) := by
  fin_cases j <;> rfl

end Cap

end

end Given_8f384dc2
