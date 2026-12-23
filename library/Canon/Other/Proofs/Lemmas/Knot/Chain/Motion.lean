import Canon.Other.Proofs.Lemmas.Knot.Chain.Linking
import Canon.Other.Proofs.Lemmas.Knot.LinkingEmbedding

/-!
# Moving chains of curves

Chains are moved by maps of space. The pairing of two cycles is kept by deformations that keep
them disjoint and by positive embeddings of space, and it vanishes when one cycle can be shrunk to
a point off the other or lies above it.

## Main statements

* `Canon.ChainLinking.pairing_mapChain_embedding`: positive embeddings keep the pairing.
* `Canon.ChainLinking.pairing_eq_zero_of_shrink`, `Canon.ChainLinking.pairing_eq_zero_of_above`.
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff

namespace Canon.ChainLinking

/-- The points of the curves of a chain. -/
def points (C : Chain) : Set V := ⋃ γ ∈ C.support, range γ

/-- A chain of continuously differentiable curves, each of which takes all its values on the unit
interval. -/
def IsSmooth (C : Chain) : Prop :=
  ∀ γ ∈ C.support, ContDiff ℝ 1 γ ∧ range γ ⊆ γ '' Icc 0 1

/-- The chain moved by a map of space. -/
def mapChain (f : V → V) : Chain →ₗ[ℤ] Chain := Finsupp.lmapDomain ℤ ℤ (f ∘ ·)

variable {C D : Chain} {f g : V → V}

lemma mem_points {p : V} : p ∈ points C ↔ ∃ γ ∈ C.support, ∃ t, γ t = p := by
  simp [points]

lemma points_add_subset : points (C + D) ⊆ points C ∪ points D := by
  classical
  intro p hp
  obtain ⟨γ, hγ, t, rfl⟩ := mem_points.1 hp
  rcases Finset.mem_union.1 (Finsupp.support_add hγ) with h | h
  exacts [.inl (mem_points.2 ⟨γ, h, t, rfl⟩), .inr (mem_points.2 ⟨γ, h, t, rfl⟩)]

lemma points_family_subset {ι : Type*} [Fintype ι] (m : ι → ℤ) (γ : ι → ℝ → V) :
    points (family m γ) ⊆ ⋃ i, range (γ i) := by
  classical
  intro p hp
  obtain ⟨η, hη, t, rfl⟩ := mem_points.1 hp
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hη)
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hi)]
  exact mem_iUnion.2 ⟨i, t, rfl⟩

lemma points_mapChain_subset : points (mapChain f C) ⊆ f '' points C := by
  classical
  intro p hp
  obtain ⟨η, hη, t, rfl⟩ := mem_points.1 hp
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hη)
  exact ⟨γ t, mem_points.2 ⟨γ, hγ, t, rfl⟩, rfl⟩

lemma IsSmooth.add (hC : IsSmooth C) (hD : IsSmooth D) : IsSmooth (C + D) := fun γ hγ => by
  classical
  rcases Finset.mem_union.1 (Finsupp.support_add hγ) with h | h
  exacts [hC γ h, hD γ h]

lemma isSmooth_family {ι : Type*} [Fintype ι] {m : ι → ℤ} {γ : ι → ℝ → V}
    (h : ∀ i, ContDiff ℝ 1 (γ i) ∧ range (γ i) ⊆ γ i '' Icc 0 1) :
    IsSmooth (family m γ) := fun η hη => by
  classical
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hη)
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hi)]
  exact h i

lemma IsSmooth.mapChain (hC : IsSmooth C) (hf : ContDiff ℝ 1 f) :
    IsSmooth (mapChain f C) := fun η hη => by
  classical
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hη)
  refine ⟨hf.comp (hC γ hγ).1, ?_⟩
  rw [range_comp, image_comp]
  exact image_mono (hC γ hγ).2

lemma IsSmooth.isCompact_points (hC : IsSmooth C) : IsCompact (points C) :=
  C.support.finite_toSet.isCompact_biUnion fun γ hγ => by
    rw [(hC γ hγ).2.antisymm (image_subset_range _ _)]
    exact isCompact_Icc.image (hC γ hγ).1.continuous

@[simp]
lemma mapChain_single (γ : ℝ → V) (m : ℤ) :
    mapChain f (Finsupp.single γ m) = Finsupp.single (f ∘ γ) m := by
  simp [mapChain]

lemma mapChain_family {ι : Type*} [Fintype ι] (m : ι → ℤ) (γ : ι → ℝ → V) :
    mapChain f (family m γ) = family m fun i => f ∘ γ i := by
  simp [family]

lemma mapChain_mapChain : mapChain f (mapChain g C) = mapChain (f ∘ g) C := by
  simp [mapChain, ← Finsupp.mapDomain_comp, comp_def]

@[simp] lemma mapChain_id : mapChain id C = C := by
  simp only [mapChain, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_id

lemma boundary_mapChain (f : V → V) (C : Chain) :
    boundary (mapChain f C) = Finsupp.mapDomain f (boundary C) := by
  induction C using Finsupp.induction_linear with
  | zero => simp
  | add C D hC hD => simp [Finsupp.mapDomain_add, hC, hD]
  | single γ m =>
    simp [boundary, Finsupp.mapDomain_smul, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]

lemma eq_family (C : Chain) :
    C = family (fun γ : C.support => C γ) (fun γ : C.support => (γ : ℝ → V)) := by
  rw [family, Finset.sum_coe_sort C.support fun γ => Finsupp.single γ (C γ)]
  exact C.sum_single.symm

lemma pairing_comm (hC : IsSmooth C) (hD : IsSmooth D) (h : Disjoint (points C) (points D)) :
    pairing D C = pairing C D := by
  rw [eq_family C, eq_family D, pairing_family, pairing_family, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [gauss_comm (hC _ i.2).1 (hD _ j.2).1 fun s t e => Set.disjoint_left.1 h
    (mem_points.2 ⟨_, i.2, s, rfl⟩) (mem_points.2 ⟨_, j.2, t, e.symm⟩)]
  ring

/-- The pairing of moved cycles is constant along a deformation that keeps them disjoint. -/
theorem pairing_mapChain_eq_of_homotopy (hC : IsSmooth C) (hD : IsSmooth D)
    (hC0 : boundary C = 0) (hD0 : boundary D = 0) {F G : ℝ → V → V}
    (hF : ContDiff ℝ 1 (uncurry F)) (hG : ContDiff ℝ 1 (uncurry G)) {S : Set ℝ}
    (hS : IsPreconnected S)
    (hne : ∀ u ∈ S, Disjoint (F u '' points C) (G u '' points D)) {u v : ℝ} (hu : u ∈ S)
    (hv : v ∈ S) :
    pairing (mapChain (F u) C) (mapChain (G u) D) =
      pairing (mapChain (F v) C) (mapChain (G v) D) := by
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hcd : ∀ {H : ℝ → V → V}, ContDiff ℝ 1 (uncurry H) → ∀ x, ContDiff ℝ 1 (H x) :=
    fun hH x => hH.comp (contDiff_const.prodMk contDiff_id)
  have hd : ∀ {H : ℝ → V → V}, ContDiff ℝ 1 (uncurry H) → ∀ {γ : ℝ → V}, ContDiff ℝ 1 γ →
      Continuous fun p : S × ℝ => deriv (H p.1 ∘ γ) p.2 := fun {H} hH {γ} hγ => by
    have e : ∀ (x t : ℝ), deriv (H x ∘ γ) t =
        fderiv ℝ (uncurry H) (x, γ t) (0, deriv γ t) := fun x t =>
      (((hH.differentiable one_ne_zero (x, γ t)).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk ((hγ.differentiable one_ne_zero t).hasDerivAt))).deriv
    simp only [e]
    exact ((hH.continuous_fderiv one_ne_zero).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (hγ.continuous.comp continuous_snd))).clm_apply
      (continuous_const.prodMk ((hγ.continuous_deriv le_rfl).comp continuous_snd))
  have hc : ∀ {H : ℝ → V → V}, ContDiff ℝ 1 (uncurry H) → ∀ {γ : ℝ → V}, ContDiff ℝ 1 γ →
      Continuous fun p : S × ℝ => (H p.1 ∘ γ) p.2 := fun {_} hH {γ} hγ =>
    hH.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (hγ.continuous.comp continuous_snd))
  have key := pairing_eq_of_homotopy (X := S) (m := fun γ : C.support => C γ)
    (n := fun δ : D.support => D δ) (Γ := fun x γ => F x ∘ (γ : ℝ → V))
    (Δ := fun x δ => G x ∘ (δ : ℝ → V))
    (fun γ => hc hF (hC _ γ.2).1) (fun γ => hd hF (hC _ γ.2).1)
    (fun δ => hc hG (hD _ δ.2).1) (fun δ => hd hG (hD _ δ.2).1)
    (fun x γ => (hcd hF x).comp (hC _ γ.2).1) (fun x δ => (hcd hG x).comp (hD _ δ.2).1)
    (fun x => by rw [← mapChain_family, ← eq_family, boundary_mapChain, hC0, Finsupp.mapDomain_zero])
    (fun x => by rw [← mapChain_family, ← eq_family, boundary_mapChain, hD0, Finsupp.mapDomain_zero])
    (fun x γ δ s t => (hne x x.2).ne_of_mem ⟨_, mem_points.2 ⟨_, γ.2, s, rfl⟩, rfl⟩
      ⟨_, mem_points.2 ⟨_, δ.2, t, rfl⟩, rfl⟩) ⟨u, hu⟩ ⟨v, hv⟩
  simpa only [← mapChain_family, ← eq_family] using key

/-- An injective smooth map with positive Jacobian determinant keeps the pairing of disjoint
cycles. -/
theorem pairing_mapChain_embedding (hC : IsSmooth C) (hD : IsSmooth D) (hC0 : boundary C = 0)
    (hD0 : boundary D = 0) (h : Disjoint (points C) (points D)) (hf : ContDiff ℝ ∞ f)
    (hinj : Injective f)
    (hdet : 0 < (Matrix.of fun i j => fderiv ℝ f 0 (EuclideanSpace.single j 1) i).det) :
    pairing (mapChain f C) (mapChain f D) = pairing C D := by
  obtain ⟨a, b, L, M, hdis, hsum⟩ :=
    exists_loops_pairing (by rwa [← eq_family C]) (by rwa [← eq_family D])
      (fun γ : C.support => (hC _ γ.2).1) (fun δ : D.support => (hD _ δ.2).1)
      fun γ δ s t => h.ne_of_mem (mem_points.2 ⟨_, γ.2, s, rfl⟩) (mem_points.2 ⟨_, δ.2, t, rfl⟩)
  have h1 := hsum f (hf.of_le (by simp)) hinj
  have h2 := hsum id contDiff_id injective_id
  simp only [← mapChain_family, ← eq_family, mapChain_id] at h1 h2
  refine mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 (period_pos _).ne')
    (Nat.cast_ne_zero.2 (period_pos _).ne')) (h1.trans (Eq.trans ?_ h2.symm))
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    gaussLinkingIntegral_comp_embedding (hdis k l) hf hinj hdet

/-- A chain at one point pairs to zero. -/
lemma pairing_mapChain_const (p : V) (C D : Chain) : pairing (mapChain (fun _ => p) C) D = 0 := by
  rw [eq_family C, eq_family D, mapChain_family, pairing_family]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  simp [gaussLinkingIntegral, comp_def, Matrix.det_fin_three]

/-- A cycle that shrinks to a point off another one has pairing zero with it. -/
theorem pairing_eq_zero_of_shrink (hC : IsSmooth C) (hD : IsSmooth D) (hC0 : boundary C = 0)
    (hD0 : boundary D = 0) (hf : ContDiff ℝ 1 f) (c : V)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ points C, f (c + u • (p - c)) ∉ points D) :
    pairing (mapChain f C) D = 0 ∧ pairing D (mapChain f C) = 0 := by
  have key := pairing_mapChain_eq_of_homotopy (F := fun u p => f (c + u • (p - c)))
    (G := fun _ p => p) hC hD hC0 hD0
    (hf.comp (contDiff_const.add (contDiff_fst.smul (contDiff_snd.sub contDiff_const))))
    contDiff_snd isPreconnected_Icc (fun u hu => Set.disjoint_left.2 fun x ⟨p, hp, e⟩ ⟨q, hq, e'⟩ =>
      hne u hu p hp (by rw [show f (c + u • (p - c)) = x from e, ← show q = x from e']; exact hq))
    (right_mem_Icc.2 zero_le_one)
    (left_mem_Icc.2 zero_le_one)
  have h1 : (fun p : V => f (c + (1 : ℝ) • (p - c))) = f := funext fun p => by simp
  have h0 : (fun p : V => f (c + (0 : ℝ) • (p - c))) = fun _ => f c := funext fun p => by simp
  simp only [h1, h0, show (fun p : V => p) = id from rfl, mapChain_id] at key
  rw [pairing_mapChain_const] at key
  refine ⟨key, ?_⟩
  rw [pairing_comm (hC.mapChain hf) hD ?_, key]
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨p, hp, rfl⟩ := points_mapChain_subset hx
  exact hne 1 (right_mem_Icc.2 zero_le_one) p hp (by simpa using hx')

/-- Two cycles pair to zero if, over each point of the plane of the first two coordinates, the
first is above the second. -/
theorem pairing_eq_zero_of_above (hC : IsSmooth C) (hD : IsSmooth D) (hC0 : boundary C = 0)
    (hD0 : boundary D = 0)
    (h : ∀ p ∈ points C, ∀ q ∈ points D, p 0 = q 0 → p 1 = q 1 → q 2 < p 2) :
    pairing C D = 0 := by
  have hb : ∀ {A : Chain}, IsSmooth A → ∃ K : ℝ, ∀ p ∈ points A, |p 2| ≤ K := fun {A} hA => by
    obtain ⟨K, hK⟩ := hA.isCompact_points.exists_bound_of_continuousOn
      (f := fun p : V => p 2) (by fun_prop)
    exact ⟨K, fun p hp => by simpa using hK p hp⟩
  obtain ⟨K, hK⟩ := hb hC
  obtain ⟨K', hK'⟩ := hb hD
  set e : V := EuclideanSpace.single 2 1 with he
  set M : ℝ := max 0 K + max 0 K' + 1
  have hM : 0 ≤ M := by positivity
  have key := pairing_mapChain_eq_of_homotopy (F := fun u p => p + u • e) (G := fun _ p => p)
    hC hD hC0 hD0 (contDiff_snd.add (contDiff_fst.smul contDiff_const)) contDiff_snd
    isPreconnected_Icc (S := Icc 0 M) (fun u hu => Set.disjoint_left.2 ?_) (right_mem_Icc.2 hM)
    (left_mem_Icc.2 hM)
  · simp only [zero_smul, add_zero, show (fun p : V => p) = id from rfl, mapChain_id] at key
    rw [← key]
    refine (pairing_eq_zero_of_shrink hC hD hC0 hD0 (f := fun p => p + M • e) (by fun_prop)
      0 fun u hu p hp hq => ?_).1
    have hv := hK' _ hq
    simp [he] at hv
    have h1 := abs_le.1 (hK p hp)
    nlinarith [abs_le.1 hv, hu.1, hu.2, le_max_right 0 K, le_max_right 0 K', le_max_left 0 K]
  · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e'⟩
    have h0 : q 0 = p 0 := by simpa [he] using congrArg (· 0) e'
    have h1 : q 1 = p 1 := by simpa [he] using congrArg (· 1) e'
    have h2 : q 2 = p 2 + u := by simpa [he] using congrArg (· 2) e'
    linarith [h p hp q hq h0.symm h1.symm, hu.1]

end Canon.ChainLinking
