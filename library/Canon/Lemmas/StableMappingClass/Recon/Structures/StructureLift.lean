/-
Lifting families of framed curves to families of complex structures on a fixed surface.
-/
import Canon.Lemmas.StableMappingClass.Recon.Structures.CoordinateFamily
import Canon.Lemmas.StableMappingClass.Recon.Structures.DiscModel
import Canon.Lemmas.StableMappingClass.Recon.Structures.EveryCurve
import Canon.Lemmas.StableMappingClass.Recon.Structures.FibreLift
import Canon.Lemmas.StableMappingClass.Recon.Structures.SliceBiholomorph

/-!
# Lifting to families of metrics

Let `T` trivialise a ball family near a fibre, let `c` map parameters smoothly to its base, and
let coordinates `ξ` at the sections be given which take prescribed vectors to `1`.  On a fixed
surface with parametrised discs there are then a family of diffeomorphisms `η` onto the fibres and
a family of normalised metrics whose curves are the fibres, such that on every disc of radius two
`η` reads in the coordinates as the squashed disc.  So near the discs it is determined by the
coordinates and the radius, and the framed curves of the metrics with the vectors of the discs are
the given ones.

## Main definitions

* `StableMappingClass.Recon.IsStructureLift`: such a pair of families.

## Main results

* `StableMappingClass.Recon.exists_isStructureLift`: they exist for every small radius.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d N : ℕ} {B : BallFamilyData g n d}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] (o : Manifold.Orientation (𝓡 2) X)

/-- Diffeomorphisms `η` of the surface onto the fibres over `c`, with the inverses `η'`, and
normalised metrics `γ` making them biholomorphic, which over `K` read the discs `e` in the
coordinates `ξ` as discs of radius `r` and take their vectors to `v`. -/
structure IsStructureLift (e : Fin n → Plane → X) (g₀ : MetricField X)
    (c : (Fin N → ℝ) → Fin d → ℂ) (ξ : Fin n → (Fin N → ℝ) × B.total → ℂ)
    (W : Fin n → Set ((Fin N → ℝ) × B.total)) (v : (Fin N → ℝ) → Fin n → ℂ) (r : ℝ)
    (K U : Set (Fin N → ℝ)) (η : (Fin N → ℝ) × X → B.total)
    (η' : (Fin N → ℝ) × B.total → X) (γ : (Fin N → ℝ) → MetricField X) : Prop where
  isOpen : IsOpen U
  convex : Convex ℝ U
  subset : K ⊆ U
  mem_ball : ∀ p ∈ U, c p ∈ ball (0 : Fin d → ℂ) 1
  contMDiffOn : ContMDiffOn (𝓘(ℝ, Fin N → ℝ).prod (𝓡 2)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ η (U ×ˢ univ)
  exists_contMDiffOn_inverse : ∃ V : Set (Fin d → ℂ), IsOpen V ∧ MapsTo c U V ∧
    ContMDiffOn (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, Fin (d + 1) → ℂ)) (𝓡 2) ∞ η' (U ×ˢ (B.proj ⁻¹' V))
  proj_apply : ∀ p ∈ U, ∀ x, B.proj (η (p, x)) = c p
  left_inv : ∀ p ∈ U, ∀ x, η' (p, η (p, x)) = x
  right_inv : ∀ p ∈ U, ∀ y, B.proj y = c p → η (p, η' (p, y)) = y
  apply_centre : ∀ j, ∀ p ∈ K, η (p, e j 0) = B.sect j (c p)
  coord_eq : ∀ j, ∀ p ∈ K, ∀ z : Plane, ‖z‖ < 2 →
    (p, η (p, e j z)) ∈ W j ∧ ξ j (p, η (p, e j z)) = discModel o (e j) (discSquash r z)
  isMetricFamilyOn : IsMetricFamilyOn U γ
  formDet_eq : ∀ p ∈ U, ∀ x, formDet (γ p x) = formDet (g₀ x)
  exists_biholomorph : ∀ p (hp : p ∈ U),
    ∃ E : RiemannSurface.Biholomorph (IsothermalSurface o (isMetricFamilyOn.isMetric hp))
        (B.curve ⟨c p, mem_ball p hp⟩).carrier,
      (∀ x, B.incl ⟨c p, mem_ball p hp⟩
        (E.toEquiv (toIsothermal o (isMetricFamilyOn.isMetric hp) x)) = η (p, x)) ∧
      (p ∈ K → ∀ j, curveDeriv E.toEquiv (toIsothermal o (isMetricFamilyOn.isMetric hp) (e j 0))
        (tangentVector o (isMetricFamilyOn.isMetric hp) (e j 0)
          (planeDeriv (e j) 0 (planeBasis 0))) = v p j)

variable {o}

/-- **Families of framed curves lift to families of metrics with exact discs.** -/
theorem exists_isStructureLift [ConnectedSpace X] (hX : Surface.IsOfType X g 0 0)
    {b₀ : BallBase d} (T : FibreTrivialisation B b₀) {e : Fin n → Plane → X}
    (he : ∀ j, ContMDiff (𝓡 2) (𝓡 2) ∞ (e j)) (hei : ∀ j, Injective (e j))
    (hed : ∀ j z, Bijective (planeDeriv (e j) z))
    (hdis : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) {g₀ : MetricField X}
    (hg₀ : IsMetricFamilyOn (univ : Set (Fin N → ℝ)) fun _ => g₀)
    {U₀ K : Set (Fin N → ℝ)} (hU₀ : IsOpen U₀) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKne : K.Nonempty) (hKU : K ⊆ U₀) {c : (Fin N → ℝ) → Fin d → ℂ}
    (hc : ContDiffOn ℝ ∞ c U₀) (hcT : MapsTo c U₀ T.base)
    {ξ : Fin n → (Fin N → ℝ) × B.total → ℂ} {W : Fin n → Set ((Fin N → ℝ) × B.total)}
    (hW : ∀ j, IsOpen (W j))
    (hξ : ∀ j, ContMDiffOn (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, Fin (d + 1) → ℂ)) 𝓘(ℝ, ℂ) ∞ (ξ j) (W j))
    (hWm : ∀ j, ∀ p ∈ K, (p, B.sect j (c p)) ∈ W j)
    (hξ0 : ∀ j, ∀ p ∈ K, ξ j (p, B.sect j (c p)) = 0) {v : (Fin N → ℝ) → Fin n → ℂ}
    (hξv : ∀ j p (hp : p ∈ K),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun y => ξ j (p, B.incl ⟨c p, T.base_subset (hcT (hKU hp))⟩ y))
          ((B.curve ⟨c p, T.base_subset (hcT (hKU hp))⟩).mark j) ∧
        curveDeriv (fun y => ξ j (p, B.incl ⟨c p, T.base_subset (hcT (hKU hp))⟩ y))
          ((B.curve ⟨c p, T.base_subset (hcT (hKU hp))⟩).mark j) (v p j) = 1) :
    ∃ r₀ > (0 : ℝ), ∀ r, 0 < r → r < r₀ →
      ∃ U η η' γ, U ⊆ U₀ ∧ IsStructureLift o e g₀ c ξ W v r K U η η' γ := by
  obtain ⟨p₀, hp₀⟩ := hKne
  obtain ⟨m, hm⟩ : ∃ m : Fin n → X, ∀ j, m j = e j 0 := ⟨fun j => e j 0, fun _ => rfl⟩
  have hmi : Injective m := fun i j h => by
    by_contra hij
    exact disjoint_left.1 (hdis hij) (mem_range_self (0 : Plane))
      (by rw [← hm i, h, hm j]; exact mem_range_self _)
  obtain ⟨f, hf, hf', hfdet, hfm⟩ :=
    exists_diffeomorphism_curve o hX hmi (B.curve b₀) (B.nodes_eq b₀)
  -- the trivialised family on the surface
  obtain ⟨η₀, hη₀⟩ : ∃ η₀ : (Fin N → ℝ) × X → B.total, ∀ q, η₀ q = T.map (f q.2, c q.1) :=
    ⟨_, fun _ => rfl⟩
  have hcs : ContMDiffOn (𝓘(ℝ, Fin N → ℝ).prod (𝓡 2)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun q : (Fin N → ℝ) × X => c q.1) (U₀ ×ˢ univ) :=
    hc.contMDiffOn.comp contMDiff_fst.contMDiffOn fun q hq => hq.1
  have hη₀s : ContMDiffOn (𝓘(ℝ, Fin N → ℝ).prod (𝓡 2)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ η₀
      (U₀ ×ˢ univ) :=
    (T.contMDiffOn_map.comp ((hf.comp contMDiff_snd).contMDiffOn.prodMk hcs)
      fun q hq => ⟨trivial, hcT hq.1⟩).congr fun q _ => hη₀ q
  have hη₀m : ∀ j, ∀ p ∈ U₀, η₀ (p, m j) = B.sect j (c p) := fun j p hp => by
    rw [hη₀]
    exact (congrArg (fun y => T.map (y, c p)) (hfm j)).trans (T.map_mark j _ (hcT hp))
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀ : Fin n → (Fin N → ℝ) × X → ℂ,
      ∀ j q, ξ₀ j q = ξ j (q.1, η₀ q) := ⟨_, fun _ _ => rfl⟩
  let W₀ : Fin n → Set ((Fin N → ℝ) × X) := fun j =>
    U₀ ×ˢ univ ∩ (fun q => (q.1, η₀ q)) ⁻¹' W j
  have hW₀ : ∀ j, IsOpen (W₀ j) := fun j =>
    (continuous_fst.continuousOn.prodMk hη₀s.continuousOn).isOpen_inter_preimage
      (hU₀.prod isOpen_univ) (hW j)
  have hξ₀s : ∀ j, ContMDiffOn (𝓘(ℝ, Fin N → ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (ξ₀ j) (W₀ j) := fun j =>
    ((hξ j).comp (contMDiff_fst.contMDiffOn.prodMk (hη₀s.mono inter_subset_left))
      fun q hq => hq.2).congr fun q _ => hξ₀ j q
  have hmW₀ : ∀ j, ∀ p ∈ K, (p, m j) ∈ W₀ j := fun j p hp => ⟨⟨hKU hp, trivial⟩, by
    change (p, η₀ (p, m j)) ∈ W j
    rw [hη₀m j p (hKU hp)]
    exact hWm j p hp⟩
  have hξ₀0 : ∀ j, ∀ p ∈ K, ξ₀ j (p, m j) = 0 := fun j p hp => by
    rw [hξ₀, hη₀m j p (hKU hp)]
    exact hξ0 j p hp
  -- the coordinates are positive at the centres
  have hdet : ∀ j, ∀ p ∈ K, 0 < (coordDeriv o (fun x => ξ₀ j (p, x)) (m j)).det := by
    intro j p hp
    obtain ⟨hincl, hinj, -, hrange, hmark⟩ :=
      B.isFibre_incl ⟨c p, T.base_subset (hcT (hKU hp))⟩
    choose E hE using fun x : X => hrange.superset
      (show T.map (f x, c p) ∈ B.proj ⁻¹' {c p} from T.proj_map _ _ (hcT (hKU hp)))
    have hEη : B.incl ⟨c p, T.base_subset (hcT (hKU hp))⟩ ∘ E = fun x => T.map (f x, c p) :=
      funext hE
    have hd : ∀ x, MDifferentiableAt (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ)
        (B.incl ⟨c p, T.base_subset (hcT (hKU hp))⟩ ∘ E) x := fun x =>
      hEη ▸ ((T.contMDiff_slice (hcT (hKU hp))).comp hf).mdifferentiable (by simp) x
    have hEpos := (isPositiveSlice_incl_comp_iff o hd fun x => hEη ▸
      T.injective_mfderiv_comp hf hf' f.symm_apply_apply (hcT (hKU hp)) x).1
      (hEη ▸ T.isPositiveSlice o hf hf' f.symm_apply_apply hfdet (hcT (hKU hp))) (m j)
    have hEm : E (m j) = (B.curve ⟨c p, T.base_subset (hcT (hKU hp))⟩).mark j := hinj (by
      rw [hE, hmark j, ← hη₀ (p, m j)]
      exact hη₀m j p (hKU hp))
    obtain ⟨hFd, hF1⟩ := hξv j p hp
    have hfun : (fun x => ξ₀ j (p, x)) =
        (fun y => ξ j (p, B.incl ⟨c p, T.base_subset (hcT (hKU hp))⟩ y)) ∘ E := funext fun x => by
      rw [hξ₀, hη₀, comp_apply, hE]
    obtain ⟨hEc, hEd⟩ := mdifferentiableAt_fibreLift (hd (m j))
    rw [hfun, det_coordDeriv_comp o hEc hEd (hEm.symm ▸ hFd), hEm]
    refine mul_pos (Complex.normSq_pos.2 fun h0 => ?_) (hEm ▸ hEpos)
    rw [← mul_one (v p j), ← smul_eq_mul, map_smul, h0, smul_zero] at hF1
    exact zero_ne_one hF1
  have hbij : ∀ j, ∀ p ∈ K,
      Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun x => ξ₀ j (p, x)) (m j)) := fun j p hp =>
    (Function.Bijective.of_comp_iff (f := ⇑(mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun x => ξ₀ j (p, x)) (m j)))
      (orientedModel o (m j)).symm.bijective).1
      ((coordDeriv o (fun x => ξ₀ j (p, x)) (m j)).toContinuousLinearEquivOfDetNeZero
        (hdet j p hp).ne').bijective
  obtain ⟨φ, φ', hφ, hφ', hinv, hφm, hφξ⟩ := exists_diffeomorph_family_eq_coord hW₀ hξ₀s hK hKc
    hmi hmW₀ hξ₀0 hbij hp₀
  have hφ'm : ∀ j, φ' (p₀, m j) = m j := fun j => by
    conv_lhs => rw [← hφm j p₀ hp₀]
    exact (hinv p₀ _).1
  -- made the identity at the base parameter
  have hΩ : ∀ j, ∀ᶠ x in 𝓝 (m j), ∀ p ∈ K, (p, φ (p, φ' (p₀, x))) ∈ W₀ j ∧
      ξ₀ j (p, φ (p, φ' (p₀, x))) = ξ₀ j (p₀, x) := fun j => by
    have ht : Tendsto (fun x => φ' (p₀, x)) (𝓝 (m j)) (𝓝 (m j)) := by
      have h := (hφ'.continuous.comp (continuous_const.prodMk continuous_id)).tendsto
        (f := fun x : X => φ' (p₀, x)) (m j)
      simpa only [comp_def, id, hφ'm j] using h
    filter_upwards [ht.eventually (hφξ j)] with x hx p hp
    have h₀ := (hx p₀ hp₀).2
    rw [(hinv p₀ x).2] at h₀
    exact ⟨(hx p hp).1, (hx p hp).2.trans h₀.symm⟩
  choose Ω hΩsub hΩo hmΩ using fun j => mem_nhds_iff.1 (hΩ j)
  obtain ⟨r₀, hr₀, hmodel⟩ := exists_isotopy_eqOn_discs o he hei hed hdis
    (W := fun j => Ω j ∩ {x | (p₀, x) ∈ W₀ j}) (ξ := fun j x => ξ₀ j (p₀, x))
    (fun j => (hΩo j).inter ((hW₀ j).preimage (continuous_const.prodMk continuous_id)))
    (fun j => (hξ₀s j).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun x hx => hx.2)
    (fun j => hm j ▸ ⟨hmΩ j, hmW₀ j p₀ hp₀⟩) (fun j => hm j ▸ hξ₀0 j p₀ hp₀)
    (fun j => hm j ▸ hdet j p₀ hp₀)
  refine ⟨r₀, hr₀, fun r hr hrr => ?_⟩
  obtain ⟨F, F', hF, hF', hFinv, hF0, hFc, hFξ⟩ := hmodel r hr hrr
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU₀ hKU
  obtain ⟨U, hUdef⟩ : ∃ U, U = thickening δ K := ⟨_, rfl⟩
  have hUo : IsOpen U := hUdef ▸ isOpen_thickening
  have hUc : Convex ℝ U := hUdef ▸ hKc.thickening δ
  have hKU' : K ⊆ U := hUdef ▸ self_subset_thickening hδ K
  have hUU₀ : U ⊆ U₀ := hUdef ▸ hδU
  -- the diffeomorphisms
  obtain ⟨χ, hχdef⟩ : ∃ χ : (Fin N → ℝ) × X → X,
      ∀ p x, χ (p, x) = φ (p, φ' (p₀, F (1, x))) :=
    ⟨fun q => φ (q.1, φ' (p₀, F (1, q.2))), fun _ _ => rfl⟩
  obtain ⟨χ', hχ'def⟩ : ∃ χ' : (Fin N → ℝ) × X → X,
      ∀ p x, χ' (p, x) = F' (1, φ (p₀, φ' (p, x))) :=
    ⟨fun q => F' (1, φ (p₀, φ' q)), fun _ _ => rfl⟩
  have hχ : ContMDiff (𝓘(ℝ, Fin N → ℝ).prod (𝓡 2)) (𝓡 2) ∞ χ :=
    (hφ.comp (contMDiff_fst.prodMk (hφ'.comp (contMDiff_const.prodMk (hF.comp
      (contMDiff_const.prodMk contMDiff_snd)))))).congr fun q => hχdef q.1 q.2
  have hχ' : ContMDiff (𝓘(ℝ, Fin N → ℝ).prod (𝓡 2)) (𝓡 2) ∞ χ' :=
    (hF'.comp (contMDiff_const.prodMk (hφ.comp (contMDiff_const.prodMk hφ')))).congr
      fun q => hχ'def q.1 q.2
  have hχinv : ∀ p x, χ' (p, χ (p, x)) = x ∧ χ (p, χ' (p, x)) = x := fun p x => by
    simp only [hχdef, hχ'def, (hinv _ _).1, (hinv _ _).2, (hFinv _ _).1, (hFinv _ _).2, and_self]
  obtain ⟨η, hη⟩ : ∃ η : (Fin N → ℝ) × X → B.total,
      ∀ p x, η (p, x) = η₀ (p, χ (p, x)) := ⟨fun q => η₀ (q.1, χ q), fun _ _ => rfl⟩
  have hηs : ContMDiffOn (𝓘(ℝ, Fin N → ℝ).prod (𝓡 2)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ η (U ×ˢ univ) :=
    (hη₀s.comp (contMDiff_fst.prodMk hχ).contMDiffOn
      fun q hq => ⟨hUU₀ hq.1, trivial⟩).congr fun q _ => hη q.1 q.2
  have hηT : ∀ p x, η (p, x) = T.map (f (χ (p, x)), c p) := fun p x => by rw [hη, hη₀]
  have hproj : ∀ p ∈ U, ∀ x, B.proj (η (p, x)) = c p := fun p hp x => by
    rw [hηT]
    exact T.proj_map _ _ (hcT (hUU₀ hp))
  -- each of them is a diffeomorphism followed by the trivialisation
  have hsl : ∀ p, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => f (χ (p, x))) ∧
      ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun y => χ' (p, f.symm y)) := fun p =>
    ⟨hf.comp (hχ.comp (contMDiff_const.prodMk contMDiff_id)),
      hχ'.comp (contMDiff_const.prodMk hf')⟩
  have himm : ∀ p ∈ U, ∀ x,
      Injective (mfderiv (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) (fun x' => η (p, x')) x) := fun p hp x => by
    rw [funext (hηT p)]
    exact T.injective_mfderiv_comp (hsl p).1 (hsl p).2
      (fun y => by rw [f.symm_apply_apply, (hχinv p y).1]) (hcT (hUU₀ hp)) x
  have hpos₀ : IsPositiveSlice o fun x => η (p₀, x) := by
    have h : (fun x => η (p₀, x)) = fun x => T.map (f (F (1, x)), c p₀) := funext fun x => by
      rw [hηT, hχdef, (hinv p₀ _).2]
    rw [h]
    refine isPositiveSlice_of_isPreconnected (P := ℝ) (U := univ) (c := fun _ => c p₀)
      (H := fun q : ℝ × X => T.map (f (F q), c p₀)) isOpen_univ isPreconnected_univ
      (T.contMDiffOn_map.comp ((hf.comp hF).prodMk contMDiff_const).contMDiffOn
        fun q _ => ⟨trivial, hcT (hKU hp₀)⟩)
      (fun t _ x => T.proj_map _ _ (hcT (hKU hp₀)))
      (fun t _ x => T.injective_mfderiv_comp
        (hf.comp (hF.comp (contMDiff_const.prodMk contMDiff_id)))
        (hF'.comp (contMDiff_const.prodMk hf'))
        (fun y => by
          change F' (t, f.symm (f (F (t, y)))) = y
          rw [f.symm_apply_apply, (hFinv t y).1]) (hcT (hKU hp₀)) x)
      (mem_univ (0 : ℝ)) ?_ (mem_univ _)
    simp only [hF0]
    exact T.isPositiveSlice o hf hf' f.symm_apply_apply hfdet (hcT (hKU hp₀))
  have hpos : ∀ p ∈ U, IsPositiveSlice o fun x => η (p, x) := fun p hp =>
    isPositiveSlice_of_isPreconnected hUo hUc.isPreconnected hηs hproj himm (hKU' hp₀) hpos₀ hp
  -- the metrics
  have hgU : IsMetricFamilyOn U fun _ => g₀ := hg₀.mono (subset_univ _)
  have hsm := isMetricFamilyOn_sliceMetric hUo hgU hηs hproj himm
  have hγ := hgU.normalise hsm
  refine ⟨U, η, fun q => χ' (q.1, f.symm (T.retraction q.2)),
    fun p => normalise g₀ (sliceMetric g₀ fun x => η (p, x)), hUU₀, hUo, hUc, hKU',
    fun p hp => T.base_subset (hcT (hUU₀ hp)), hηs,
    ⟨T.base, T.isOpen_base, fun p hp => hcT (hUU₀ hp), hχ'.comp_contMDiffOn
      (contMDiff_fst.contMDiffOn.prodMk (hf'.comp_contMDiffOn
        (T.contMDiffOn_retraction.comp contMDiff_snd.contMDiffOn fun q hq => hq.2)))⟩,
    hproj, fun p hp x => ?_, fun p hp y hy => ?_, fun j p hp => ?_, fun j p hp z hz => ?_, hγ,
    fun p hp x => formDet_normalise (formDet_pos (hg₀.symm p trivial x) (hg₀.pos p trivial x))
      (formDet_pos (hsm.symm p hp x) (hsm.pos p hp x)), fun p hp => ?_⟩
  · change χ' (p, f.symm (T.retraction (η (p, x)))) = x
    rw [hηT, T.retraction_map _ _ (hcT (hUU₀ hp)), f.symm_apply_apply, (hχinv p x).1]
  · change η (p, χ' (p, f.symm (T.retraction y))) = y
    rw [hηT, (hχinv p _).2, f.apply_symm_apply, ← hy]
    exact T.map_retraction y (hy ▸ hcT (hUU₀ hp))
  · rw [hη, hχdef, hFc j, ← hm j, hφ'm j, hφm j p hp]
    exact hη₀m j p (hKU hp)
  · obtain ⟨hW', hξ'⟩ := hΩsub j (hFξ j z hz).1.1 p hp
    rw [hη, hχdef]
    exact ⟨hW'.2, (hξ₀ j _).symm.trans (hξ'.trans (hFξ j z hz).2)⟩
  -- the biholomorphism and the vectors
  have hrange : range (fun x => η (p, x)) = B.proj ⁻¹' {c p} := by
    refine Subset.antisymm (range_subset_iff.2 fun x => hproj p hp x) fun y hy =>
      ⟨χ' (p, f.symm (T.retraction y)), ?_⟩
    change η (p, χ' (p, f.symm (T.retraction y))) = y
    rw [hηT, (hχinv p _).2, f.apply_symm_apply, ← (show B.proj y = c p from hy)]
    exact T.map_retraction y ((show B.proj y = c p from hy).symm ▸ hcT (hUU₀ hp))
  have hηp : ContMDiff (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ fun x => η (p, x) :=
    contMDiffOn_univ.1 (hηs.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun x _ => ⟨hp, trivial⟩)
  obtain ⟨E, hE⟩ := exists_biholomorph_sliceMetric (b := ⟨c p, T.base_subset (hcT (hUU₀ hp))⟩)
    (hηp.of_le (by simp)) (fun x x' h => by
      rw [← (hχinv p x).1, ← (hχinv p x').1]
      simp only [hηT] at h
      have h' := congrArg T.retraction h
      rw [T.retraction_map _ _ (hcT (hUU₀ hp)), T.retraction_map _ _ (hcT (hUU₀ hp))] at h'
      rw [f.injective h'])
    hrange (himm p hp) (hpos p hp) (fun x => hgU.symm p hp x) (fun x => hgU.pos p hp x)
    (hγ.isMetric hp) fun x => ⟨_, Real.sqrt_pos.2 (div_pos
      (formDet_pos (hgU.symm p hp x) (hgU.pos p hp x))
      (formDet_pos (hsm.symm p hp x) (hsm.pos p hp x))), rfl⟩
  refine ⟨E, hE, fun hpK j => ?_⟩
  obtain ⟨hincl, hinj, -, -, hmark⟩ := B.isFibre_incl ⟨c p, T.base_subset (hcT (hUU₀ hp))⟩
  set ι := toIsothermal o (hγ.isMetric hp)
  have hEm : E.toEquiv (ι (e j 0)) = (B.curve ⟨c p, T.base_subset (hcT (hUU₀ hp))⟩).mark j :=
    hinj (by
      rw [hE, hmark j, hη, hχdef, hFc j, ← hm j, hφ'm j, hφm j p hpK]
      exact hη₀m j p (hKU hpK))
  obtain ⟨hFd, hF1⟩ := hξv j p hpK
  let G := (fun y => ξ j (p, B.incl ⟨c p, T.base_subset (hcT (hUU₀ hp))⟩ y)) ∘ E.toEquiv
  have hGd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (ι (e j 0)) :=
    (hEm.symm ▸ hFd).comp _ (E.mdifferentiable_toFun _)
  obtain ⟨-, hx, hch⟩ := isIsothermalChart_chartAt (o := o) (hg := hγ.isMetric hp) (e j 0)
  have hmf := mfderiv_comp_eq_curveDeriv_comp (f := ι) ι.continuous.continuousAt
    (hch.isIsothermalAt _ hx).1 hGd
  -- the composite is the squashed disc
  have hev : (G ∘ ι) ∘ e j =ᶠ[𝓝 0] fun z => discModel o (e j) (discSquash r z) := by
    filter_upwards [ball_mem_nhds (0 : Plane) two_pos] with z hz'
    have hz := hFξ j z (mem_ball_zero_iff.1 hz')
    change ξ j (p, B.incl _ (E.toEquiv (ι (e j z)))) = _
    obtain ⟨-, hξ'⟩ := hΩsub j hz.1.1 p hpK
    rw [hE, hη, hχdef]
    exact (hξ₀ j _).symm.trans (hξ'.trans hz.2)
  have hGι : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (G ∘ ι) (e j 0) :=
    ((hasMFDerivAt_real hGd rfl).comp (e j 0) ((mdifferentiableAt_iff _ _).2
      ⟨ι.continuous.continuousAt, ((mdifferentiableAt_iff _ _).1
        (hch.isIsothermalAt _ hx).1).2⟩).hasMFDerivAt).mdifferentiableAt
  have hone : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (G ∘ ι) (e j 0) (planeDeriv (e j) 0 (planeBasis 0)) =
      (1 : ℂ) := by
    have hc' := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℂ)) (g := G ∘ ι) (f := e j)
      (0 : Plane) hGι ((he j).mdifferentiable (by simp) 0)
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv] at hc'
    have hd : fderiv ℝ (fun z => discModel o (e j) (discSquash r z)) 0 (planeBasis 0) = (1 : ℂ) :=
      (DFunLike.congr_fun (((discModel o (e j) : Plane →L[ℝ] ℂ).hasFDerivAt).comp
        (0 : Plane) (hasFDerivAt_discSquash_zero hr)).fderiv (planeBasis 0)).trans
          (discModel_planeBasis o (e j))
    exact (DFunLike.congr_fun hc' (planeBasis 0)).symm.trans hd
  rw [hmf] at hone
  have hchain : curveDeriv G (ι (e j 0)) =
      (curveDeriv (fun y => ξ j (p, B.incl ⟨c p, T.base_subset (hcT (hUU₀ hp))⟩ y))
        (E.toEquiv (ι (e j 0)))).comp (curveDeriv E.toEquiv (ι (e j 0))) :=
    mfderiv_comp _ (hEm.symm ▸ hFd) (E.mdifferentiable_toFun _)
  rw [hchain, hEm] at hone
  set A := curveDeriv (fun y => ξ j (p, B.incl ⟨c p, T.base_subset (hcT (hUU₀ hp))⟩ y))
    ((B.curve ⟨c p, T.base_subset (hcT (hUU₀ hp))⟩).mark j)
  have hA : Injective A := fun a b h => by
    have hA' : ∀ a, A a = a * A 1 := fun a => by
      conv_lhs => rw [← mul_one a, ← smul_eq_mul, map_smul, smul_eq_mul]
    have h1 : A 1 ≠ 0 := fun h0 => zero_ne_one
      (((hA' (v p j)).trans (by rw [h0, mul_zero])).symm.trans hF1)
    exact mul_right_cancel₀ h1 ((hA' a).symm.trans (h.trans (hA' b)))
  exact hA (hone.trans hF1.symm)

end StableMappingClass.Recon
