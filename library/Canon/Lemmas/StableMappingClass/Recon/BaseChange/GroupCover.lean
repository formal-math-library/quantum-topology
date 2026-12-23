/-
Cocycles near compact sets of a product, read on the product with a finite cover of a factor.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Slicing
import Canon.Lemmas.StableMappingClass.Recon.Detection.Stratum

/-!
# A finite group over the first factor

Let a finite group act on `V` over `P`, the map being open and its fibres the orbits, and let the
points of the spaces be without local cohomology.  A cocycle of `P × X` near a compact set is null
there as soon as its pull-back to `V × X` is, and an invariant cocycle of `V` near the preimage of
a compact set is, up to a null one, pulled back from `P`.

## Main results

* `exists_nhd_preimage_subset`: neighbourhoods of orbits come from below;
* `isNullNear_of_pullback_prodMap`: injectivity;
* `exists_isClosedNear_pullback`: surjectivity onto the invariant cocycles.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open StableMappingClass.Moduli

universe u v

noncomputable section

namespace StableMappingClass.Recon

variable {V : Type v} [TopologicalSpace V] {P : Type u} [TopologicalSpace P]
  {A : Type*} [Group A] [Fintype A] [MulAction A V] [ContinuousConstSMul A V] {π : C(V, P)}

/-- A neighbourhood of an orbit contains the preimage of one of the point below. -/
theorem exists_nhd_preimage_subset (hπA : ∀ (a : A) y, π (a • y) = π y)
    (hfib : ∀ y y', π y = π y' → ∃ a : A, a • y = y') (hopen : IsOpenMap π) {x : P}
    (hx : x ∈ range π) {U : Set V} (hU : IsOpen U) (hxU : π ⁻¹' {x} ⊆ U) :
    ∃ N, IsOpen N ∧ x ∈ N ∧ π ⁻¹' N ⊆ U := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨π '' ⋂ a : A, (a • ·) ⁻¹' U, hopen _ (isOpen_iInter_of_finite fun a =>
    hU.preimage (continuous_const_smul a)), ⟨y, mem_iInter.2 fun a => hxU (hπA a y), rfl⟩, ?_⟩
  rintro z ⟨w, hw, hwz⟩
  obtain ⟨a, rfl⟩ := hfib w z hwz
  exact mem_iInter.1 hw a

variable [T2Space V] [T2Space P]

/-- A cocycle near a compact set of the image is null there when its pull-back is null near the
preimage, neighbourhoods of the fibres coming from below. -/
theorem isNullNear_of_pullback_of_proper (hπA : ∀ (a : A) y, π (a • y) = π y)
    (hfib : ∀ y y', π y = π y' → ∃ a : A, a • y = y')
    (hproper : ∀ x ∈ range π, ∀ U : Set V, IsOpen U → π ⁻¹' {x} ⊆ U →
      ∃ N, IsOpen N ∧ x ∈ N ∧ π ⁻¹' N ⊆ U)
    (hP : ∀ z ∈ range π, IsAcyclicAt z) (hV : ∀ z : V, IsAcyclicAt z) {K : Set P}
    (hK : IsCompact K) (hKr : K ⊆ range π) {j : ℕ} {u : singularCochain P ℂ j}
    (hu : IsClosedNear K u)
    (h : IsNullNear (π ⁻¹' K) (singularCochainTransport ℂ π j u)) : IsNullNear K u := by
  obtain ⟨N, hN, hKN, hu⟩ := hu
  obtain ⟨N₁, hN₁, hKN₁, hk⟩ := h
  choose M hM hzM hMN using fun z : K =>
    hproper z (hKr z.2) N₁ hN₁ ((preimage_mono (singleton_subset_iff.2 z.2)).trans hKN₁)
  obtain ⟨N', hN', hKN', -, hk'⟩ := exists_nhd_killsCycles_of_pullback (V := univ) hπA hfib
    hproper hP hV hK hKr (hN.inter (isOpen_iUnion hM))
    (fun z hz => ⟨hKN hz, mem_iUnion.2 ⟨⟨z, hz⟩, hzM ⟨z, hz⟩⟩⟩) (subset_univ _)
    (hu.mono inter_subset_left)
    (hk.mono fun w hw => let ⟨z, hz⟩ := mem_iUnion.1 hw.2; hMN z hz)
  exact ⟨N', hN', hKN', hk'⟩

/-- **Injectivity.**  A cocycle near a compact set of the image is null there when its pull-back
is null near the preimage. -/
theorem isNullNear_of_pullback (hπA : ∀ (a : A) y, π (a • y) = π y)
    (hfib : ∀ y y', π y = π y' → ∃ a : A, a • y = y') (hopen : IsOpenMap π)
    (hP : ∀ z : P, IsAcyclicAt z) (hV : ∀ z : V, IsAcyclicAt z) {K : Set P} (hK : IsCompact K)
    (hKr : K ⊆ range π) {j : ℕ} {u : singularCochain P ℂ j} (hu : IsClosedNear K u)
    (h : IsNullNear (π ⁻¹' K) (singularCochainTransport ℂ π j u)) : IsNullNear K u :=
  isNullNear_of_pullback_of_proper hπA hfib
    (fun _ hx _ hU hxU => exists_nhd_preimage_subset hπA hfib hopen hx hU hxU) (fun z _ => hP z)
    hV hK hKr hu h

/-- **Injectivity over the first factor.**  A cocycle near a compact set of `P × X` is null there
when its pull-back to `V × X` is null near the preimage. -/
theorem isNullNear_of_pullback_prodMap {X : Type u} [TopologicalSpace X] [T2Space X]
    (hπA : ∀ (a : A) y, π (a • y) = π y) (hfib : ∀ y y', π y = π y' → ∃ a : A, a • y = y')
    (hopen : IsOpenMap π) (hW : ∀ z : P × X, IsAcyclicAt z) (hV : ∀ z : V × X, IsAcyclicAt z)
    {K : Set (P × X)} (hK : IsCompact K) (hKr : ∀ z ∈ K, z.1 ∈ range π) {j : ℕ}
    {u : singularCochain (P × X) ℂ j} (hu : IsClosedNear K u)
    (h : IsNullNear (π.prodMap (ContinuousMap.id X) ⁻¹' K)
      (singularCochainTransport ℂ (π.prodMap (ContinuousMap.id X)) j u)) : IsNullNear K u := by
  let : MulAction A (V × X) :=
    { smul := fun a y => (a • y.1, y.2)
      one_smul := fun y => Prod.ext (one_smul A y.1) rfl
      mul_smul := fun a b y => Prod.ext (mul_smul a b y.1) rfl }
  have : ContinuousConstSMul A (V × X) :=
    ⟨fun a => ((continuous_const_smul a).comp continuous_fst).prodMk continuous_snd⟩
  refine isNullNear_of_pullback (A := A) (fun a y => Prod.ext (hπA a y.1) rfl) (fun y y' h => ?_)
    (hopen.prodMap IsOpenMap.id) hW hV hK (fun z hz => ?_) hu h
  · obtain ⟨a, ha⟩ := hfib y.1 y'.1 (congrArg Prod.fst h)
    exact ⟨a, Prod.ext ha (congrArg Prod.snd h :)⟩
  · obtain ⟨y, hy⟩ := hKr z hz
    exact ⟨(y, z.2), Prod.ext hy rfl⟩

/-- **Surjectivity.**  An invariant cocycle of `V` near the preimage of a compact set of the image
is, up to a null one, the pull-back of one near it. -/
theorem exists_isClosedNear_pullback (hπA : ∀ (a : A) y, π (a • y) = π y)
    (hfib : ∀ y y', π y = π y' → ∃ a : A, a • y = y') (hopen : IsOpenMap π)
    (hP : ∀ x : P, IsAcyclicAt x) (hV : ∀ y : V, IsAcyclicAt y) {K : Set P} (hK : IsCompact K)
    (hKr : K ⊆ range π) {j : ℕ} {w : singularCochain V ℂ j} (hw : IsClosedNear (π ⁻¹' K) w)
    (hinv : ∀ a : A, singularCochainTransport ℂ (translateMap A a) j w = w) :
    ∃ v : singularCochain P ℂ j, IsClosedNear K v ∧
      IsNullNear (π ⁻¹' K) (singularCochainTransport ℂ π j v - w) := by
  obtain ⟨N₁, hN₁, hKN₁, hwc⟩ := hw
  have hex : ∀ x ∈ K, ∃ M, IsOpen M ∧ x ∈ M ∧ π ⁻¹' M ⊆ N₁ := fun x hx =>
    exists_nhd_preimage_subset hπA hfib hopen (hKr hx) hN₁ fun y hy =>
      hKN₁ (show π y ∈ K by rw [show π y = x from hy]; exact hx)
  choose M hM hxM hMN using hex
  have hone : IsRelCocycleOn univ (π ⁻¹' (univ : Set P))
      (fun _ => (1 : ℂ) : singularCochain V ℂ 0) :=
    isRelCocycleOn_univ_iff.2 fun σ _ => by
      rw [singularCoboundary_apply, Fin.sum_univ_two]
      simp
  have havg : ∀ i c, GermTarget.groupAverage A (0 + i)
      (cochainCupAux (LinearMap.mul ℂ ℂ) 0 i (0 + i) (fun _ => (1 : ℂ) : singularCochain V ℂ 0)
        (singularCochainTransport ℂ π i c)) =
      cochainCupAux (LinearMap.mul ℂ ℂ) 0 i (0 + i) (fun _ => (1 : ℂ) : singularCochain V ℂ 0)
        (singularCochainTransport ℂ π i c) := fun i c => by
    refine GermTarget.groupAverage_eq_self A fun b => ?_
    rw [singularCochainTransport_cochainCupAux, singularCochainTransport_comp,
      show π.comp (translateMap A b) = π from ContinuousMap.ext (hπA b)]
    rfl
  let D := GermTarget.ofGroup A π hπA univ isClosed_univ fun _ _ _ => mem_univ _
  let Ψ : GermMap D 0 (univ : Set P) := GermMap.cupPull D Even.zero _ hone havg
  have hbij : Ψ.IsSurjectiveAt K j :=
    (Ψ.isBijectiveAt_of_forall_singleton (T := range π)
      (fun x _ l hl => absurd hl l.not_lt_zero)
      (fun x hx l _ => GermMap.cupPull_isBijectiveAt_singleton Even.zero hone havg (hP x)
        (GermTarget.isPureAt_ofGroup A π hπA hfib hV hx
          fun U hU hxU => exists_nhd_preimage_subset hπA hfib hopen hx hU hxU) l)
      K hK hKr).2
  have hcast : ∀ {p q : ℕ} (h : p = q) (c : singularCochain V ℂ q),
      ∃ c' : singularCochain V ℂ p, HEq c' c := by
    rintro p q rfl c
    exact ⟨c, HEq.rfl⟩
  obtain ⟨w', hw'⟩ := hcast (Nat.zero_add j) w
  -- the product with one is the pull-back
  have hcup : ∀ {n : ℕ} (hn : 0 + j = n) (c : singularCochain V ℂ j),
      HEq (cochainCupAux (LinearMap.mul ℂ ℂ) 0 j n (fun _ => (1 : ℂ) : singularCochain V ℂ 0) c)
        c := by
    rintro n hn c
    obtain rfl : j = n := by omega
    refine heq_of_eq (funext fun σ => ?_)
    rw [cochainCupAux_apply, LinearMap.mul_apply', one_mul]
    congr 1
    have hb : backFace j j = 𝟙 _ := simplexHom_ext_val _ _ fun i => by
      rw [backFace_val]
      have := i.isLt
      show j - (j - i.val) = i.val
      omega
    rw [hb]
    simp
  have hwD : D.IsCocycle (⋃ x : K, M x x.2) w' := by
    have key : ∀ {p : ℕ} (h : p = j) (c : singularCochain V ℂ p), HEq c w →
        D.IsCocycle (⋃ x : K, M x x.2) c := by
      rintro p rfl c hc
      obtain rfl := eq_of_heq hc
      exact ⟨GermTarget.groupAverage_eq_self A hinv, hwc.mono fun y hy => by
        obtain ⟨x, hx⟩ := mem_iUnion.1 hy
        exact hMN x x.2 hx⟩
    exact key (Nat.zero_add j) w' hw'
  obtain ⟨N', v, hN', hKN', -, hv, hnull⟩ := hbij _ (isOpen_iUnion fun x => hM _ _)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxM x hx⟩) (subset_univ _) w' hwD
  refine ⟨v, ⟨N', hN', hKN', hv⟩, π ⁻¹' N', hN'.preimage π.continuous,
    preimage_mono hKN', ?_⟩
  have key : ∀ {p : ℕ} (h : p = j) (a b : singularCochain V ℂ p) (a' b' : singularCochain V ℂ j),
      HEq a a' → HEq b b' → KillsRelCycles univ (π ⁻¹' N') (a - b) →
        KillsRelCycles univ (π ⁻¹' N') (b' - a') := by
    rintro p rfl a b a' b' ha hb hk
    obtain rfl := eq_of_heq ha
    obtain rfl := eq_of_heq hb
    intro z hz hdz
    rw [linearCombination_sub_cochain, ← neg_sub, ← linearCombination_sub_cochain, hk z hz hdz,
      neg_zero]
  exact key (Nat.zero_add j) _ _ _ _ hw' (hcup rfl _) hnull

end StableMappingClass.Recon
