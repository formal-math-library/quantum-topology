import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy.ThroughMap
import Canon.Other.Proofs.Lemmas.Manifold.Slope
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Strip
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Straightening bicollared circles of one slope on the torus

Finitely many disjoint bicollared circles of slope `r` on the torus are carried by an isotopy of
the torus to the equally spaced graphs `v = β u + 2πk/n` of a function with `β (u+2π) = β u + 2πr`,
their collars going to vertical shifts: a parallel copy of one circle goes to the linear curve,
the others are then essential bands in the strip along that curve and are straightened there.

## Main results

* `Canon.exists_torus_straightening`
-/

noncomputable section

open Set Function Topology Real
open scoped unitInterval

namespace Canon

/-- A circle with a collar is moved by an isotopy of the torus to each parallel copy in it. -/
theorem exists_isotopy_collar_slide {j : Circle × ℝ → Torus} (hj : Continuous j) {c a : ℝ}
    (ha : a ∈ Ioo (-c) c) (hji : InjOn j (univ ×ˢ Icc (-c) c))
    (hjo : IsOpen (j '' (univ ×ˢ Ioo (-c) c))) :
    ∃ S : Torus ≃ₜ Torus, AreIsotopic (Homeomorph.refl Torus) S ∧
      ∀ u, S (j (u, 0)) = j (u, a) := by
  have hc : 0 < c := by linarith [ha.1, ha.2]
  obtain ⟨f, hf, hfo, hfl, -⟩ := exists_levelShift (a := (0 : ℝ)) (b := a)
    (⟨by linarith, hc⟩ : (0 : ℝ) ∈ Ioo (-c) c) ha
  have hf0 : f 0 = a := by
    rw [hfl 0 ⟨by linarith, le_rfl⟩, div_self (by linarith)]
    ring
  set φ : I → ℝ → ℝ := fun τ s => (1 - (τ : ℝ)) * s + (τ : ℝ) * f s
  have hφm : ∀ τ, StrictMono (φ τ) := fun τ s t hst => by
    rcases τ.2.1.eq_or_lt with h | h
    · simp only [φ, ← h]; linarith
    · have h2 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.2 τ.2.2
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hst.le h2)
        (mul_lt_mul_of_pos_left (hf hst) h)
  have hφfix : ∀ τ s, s ∉ Ioo (-c) c → φ τ s = s := fun τ s hs => by
    simp only [φ, hfo s hs]; ring
  have hφs : ∀ τ, Surjective (φ τ) := fun τ => by
    refine (by fun_prop : Continuous (φ τ)).surjective ?_ ?_
    · exact Filter.tendsto_id.congr' (Filter.eventually_atTop.2 ⟨c, fun s hs =>
        (hφfix τ s fun h => h.2.not_ge hs).symm⟩)
    · exact Filter.tendsto_id.congr' (Filter.eventually_atBot.2 ⟨-c, fun s hs =>
        (hφfix τ s fun h => h.1.not_ge hs).symm⟩)
  have hφmem : ∀ τ s, s ∈ Icc (-c) c → φ τ s ∈ Icc (-c) c := fun τ s hs =>
    ⟨(hφfix τ (-c) (by simp)).symm.trans_le ((hφm τ).monotone hs.1),
      ((hφm τ).monotone hs.2).trans_eq (hφfix τ c (by simp))⟩
  let Xs : Set (Circle × ℝ) := univ ×ˢ Icc (-c) c
  have : CompactSpace Xs := isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
  let m : I × Xs → I × Xs := fun p =>
    (p.1, ⟨((p.2 : Circle × ℝ).1, φ p.1 (p.2 : Circle × ℝ).2), trivial, hφmem _ _ p.2.property.2⟩)
  have hmc : Continuous m :=
    continuous_fst.prodMk (Continuous.subtype_mk (by simp only [φ]; fun_prop) _)
  have hmb : Bijective m := by
    refine ⟨fun p p' h => ?_, fun p => ?_⟩
    · obtain ⟨τ, ⟨⟨u, s⟩, hs⟩⟩ := p
      obtain ⟨τ', ⟨⟨u', s'⟩, hs'⟩⟩ := p'
      obtain ⟨rfl, h'⟩ := Prod.mk.inj h
      obtain ⟨rfl, h''⟩ := Prod.mk.inj (congrArg Subtype.val h' : (u, φ τ s) = (u', φ τ s'))
      obtain rfl := (hφm τ).injective h''
      rfl
    · obtain ⟨τ, ⟨⟨u, s⟩, hu, hs⟩⟩ := p
      obtain ⟨s', rfl⟩ := hφs τ s
      have hs' : s' ∈ Icc (-c) c :=
        ⟨(hφm τ).le_iff_le.1 ((hφfix τ (-c) (by simp)).trans_le hs.1),
          (hφm τ).le_iff_le.1 (hs.2.trans_eq (hφfix τ c (by simp)).symm)⟩
      exact ⟨(τ, ⟨(u, s'), hu, hs'⟩), rfl⟩
  let Φ : I × Xs ≃ₜ I × Xs := hmc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective m hmb)
  have hfr : ∀ k : Xs, j (k : Circle × ℝ) ∈
      closure ((fun x : Xs => j (x : Circle × ℝ)) '' univ)ᶜ → ∀ τ, Φ (τ, k) = (τ, k) := by
    intro k hk τ
    refine Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_))
    refine hφfix τ (k : Circle × ℝ).2 fun hk' => ?_
    refine (closure_minimal (compl_subset_compl.2 ?_) hjo.isClosed_compl hk)
      ⟨(k : Circle × ℝ), ⟨trivial, hk'⟩, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, Ioo_subset_Icc_self hx.2⟩, trivial, rfl⟩
  obtain ⟨S, hS, hSe, -⟩ := exists_isotopy_through_map (j := fun x : Xs => j (x : Circle × ℝ))
    (hj.comp continuous_subtype_val) isCompact_univ Φ (fun p => rfl)
    (fun x => Prod.ext rfl (Subtype.ext (Prod.ext rfl (by
      show φ 0 (x : Circle × ℝ).2 = (x : Circle × ℝ).2
      simp [φ]))))
    (fun p hp => absurd trivial hp)
    (fun k _ k' _ h => Or.inl (Subtype.ext (hji k.2 k'.2 h)))
    fun k _ hk τ => hfr k hk τ
  refine ⟨S, hS, fun u => ?_⟩
  rw [hSe ⟨(u, 0), trivial, by constructor <;> linarith⟩ trivial]
  show j (u, φ 1 0) = j (u, a)
  simp [φ, hf0]

/-- A linear curve with `q ≠ 0` is not null-homotopic. -/
lemma not_nullhomotopic_torusCurve {p q : ℤ} (hq : q ≠ 0) : ¬ (torusCurve p q).Nullhomotopic :=
  fun h => hq (Circle.eq_zero_of_nullhomotopic_zpow (n := q) (fun _ => rfl)
    (h.comp_right ContinuousMap.fst))

/-- An isotopy of the cylinder that is constant outside the open strip descends to an isotopy of
the torus along the strip coordinates. -/
lemma exists_isotopy_torusStripMap {p q : ℤ} (hpq : IsCoprime p q) (hq : 0 < q)
    (Φ : I × (Circle × ℝ) ≃ₜ I × (Circle × ℝ)) (hΦ1 : ∀ z, (Φ z).1 = z.1)
    (hΦ0 : ∀ x, Φ (0, x) = (0, x)) (hΦout : ∀ z, z.2.2 ∉ Ioo (0 : ℝ) 1 → Φ z = z) :
    ∃ ψ : Torus ≃ₜ Torus, AreIsotopic (Homeomorph.refl Torus) ψ ∧
      ∀ x ∈ cylinderBand 0 1, ψ (torusStripMap p q x) = torusStripMap p q (Φ (1, x)).2 := by
  obtain ⟨ζ, hζ⟩ := exists_torusStripMap_mul hpq hq
  obtain ⟨ψ, hψ, hψe, -⟩ := exists_isotopy_through_map (continuous_torusStripMap (p := p) (q := q))
    (isCompact_cylinderBand 0 1) Φ hΦ1 hΦ0
    (fun x hx => hΦout x fun h => hx (mem_cylinderBand.2 ⟨h.1.le, h.2.le⟩))
    (fun x hx x' hx' h => by
      by_cases hxe : x.2 ∈ Ioo (0 : ℝ) 1
      · by_cases hxe' : x'.2 ∈ Ioo (0 : ℝ) 1
        · exact Or.inl (injOn_torusStripMap hpq hq ⟨trivial, hxe.1.le, hxe.2⟩
            ⟨trivial, hxe'.1.le, hxe'.2⟩ h)
        · refine absurd ?_ (torusStripMap_notMem_range_torusCurve hpq hq hxe)
          rw [h]
          obtain ⟨h₁, h₂⟩ := mem_cylinderBand.1 hx'
          rcases h₁.eq_or_lt with h' | h'
          · exact ⟨x'.1, by rw [← torusStripMap_zero, h']⟩
          · have h1' : x'.2 = 1 := le_antisymm h₂ (not_lt.1 fun h'' => hxe' ⟨h', h''⟩)
            exact ⟨x'.1 * ζ ^ (1 : ℤ), by rw [← torusStripMap_zero, hζ, Int.cast_one, zero_add,
              ← h1']⟩
      · by_cases hxe' : x'.2 ∈ Ioo (0 : ℝ) 1
        · refine absurd ?_ (torusStripMap_notMem_range_torusCurve hpq hq hxe')
          rw [← h]
          obtain ⟨h₁, h₂⟩ := mem_cylinderBand.1 hx
          rcases h₁.eq_or_lt with h' | h'
          · exact ⟨x.1, by rw [← torusStripMap_zero, h']⟩
          · have h1' : x.2 = 1 := le_antisymm h₂ (not_lt.1 fun h'' => hxe ⟨h', h''⟩)
            exact ⟨x.1 * ζ ^ (1 : ℤ), by rw [← torusStripMap_zero, hζ, Int.cast_one, zero_add,
              ← h1']⟩
        · exact Or.inr fun τ => ⟨hΦout (τ, x) hxe, hΦout (τ, x') hxe'⟩)
    (fun x _ hx τ => by
      have hall : torusStripMap p q '' cylinderBand 0 1 = univ := eq_univ_of_forall fun y => by
        obtain ⟨x, hx, hxy⟩ := exists_torusStripMap_eq hpq hq y
        exact ⟨x, mem_cylinderBand.2 ⟨hx.1, hx.2.le⟩, hxy⟩
      simp [hall] at hx)
  exact ⟨ψ, hψ, hψe⟩

/-- **Straightening on the torus**: disjoint bicollared circles of slope `r` are carried by an
isotopy to the graphs `v = β u + 2πk/n`, their collars to vertical shifts. -/
theorem exists_torus_straightening {B : Set Torus} (hBc : IsCompact B) (hBne : B.Nonempty)
    {e : B × Ioo (-1 : ℝ) 1 → Torus} (he : IsOpenEmbedding e)
    (he0 : ∀ b, e (b, ⟨0, by norm_num⟩) = b) {r : ℚ}
    (hB : ∀ x ∈ B, (Slope.ofRat r).IsRepresentedBy (connectedComponentIn B x))
    {β : ℝ → ℝ} (hβ : Continuous β) (hβp : ∀ u, β (u + 2 * π) = β u + 2 * π * r)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    ∃ n : ℕ, 0 < n ∧ r.den ∣ n ∧ ∃ ε : B → ℝ, IsLocallyConstant ε ∧ (∀ b, ε b = 1 ∨ ε b = -1) ∧
      ∃ ψ : Torus ≃ₜ Torus, AreIsotopic (Homeomorph.refl Torus) ψ ∧
        ψ '' B = {z | ∃ u v : ℝ, z = (Circle.exp u, Circle.exp v) ∧
          ∃ k : ℤ, v - β u = k * (2 * π / n)} ∧
        ∀ (b : B) (t : Ioo (-1 : ℝ) 1), |(t : ℝ)| ≤ a →
          ψ (e (b, t)) = ((ψ b).1, (ψ b).2 * Circle.exp (ε b * (2 * π / n) * t)) := by
  classical
  set p : ℤ := r.num with hp
  set q : ℤ := (r.den : ℤ) with hqdef
  have hq : 0 < q := by rw [hqdef]; exact_mod_cast r.den_pos
  have hpq : IsCoprime p q := Rat.isCoprime_num_den r
  have hrq : (r : ℝ) = p / q := by
    rw [hp, hqdef]
    exact_mod_cast r.cast_def (K := ℝ)
  -- the circles
  have : CompactSpace B := isCompact_iff_compactSpace.1 hBc
  have : Nonempty B := hBne.to_subtype
  have : LocallyPathConnectedSpace Circle :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).locallyPathConnectedSpace
  have hlc : ∀ b : B, IsOpen (connectedComponent b) := fun b => by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    rw [connectedComponent_eq hx]
    set y : B × Ioo (-1 : ℝ) 1 := (x, ⟨0, by norm_num⟩)
    obtain ⟨V, ⟨hVo, hyV, hVc⟩, hVr⟩ :=
      (LocallyConnectedSpace.open_connected_basis (e y)).mem_iff.1
        (he.isOpen_range.mem_nhds (mem_range_self y))
    change V ⊆ range e at hVr
    have hW : IsPreconnected (e ⁻¹' V) := by
      rw [← he.isEmbedding.isInducing.isPreconnected_image, image_preimage_eq_of_subset hVr]
      exact hVc.isPreconnected
    refine Filter.mem_of_superset ((isOpenMap_fst _ (hVo.preimage he.continuous)).mem_nhds
      (⟨y, hyV, rfl⟩ : x ∈ Prod.fst '' (e ⁻¹' V))) ?_
    exact (hW.image _ continuous_fst.continuousOn).subset_connectedComponent ⟨y, hyV, rfl⟩
  have hdisc : DiscreteTopology (ConnectedComponents B) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun i => ?_
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe i
    rw [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage,
      connectedComponents_preimage_singleton]
    exact hlc b
  have : CompactSpace (ConnectedComponents B) := ⟨by
    rw [← ConnectedComponents.range_coe]; exact isCompact_range ConnectedComponents.continuous_coe⟩
  let ι := ConnectedComponents B
  have : Fintype ι := @Fintype.ofFinite _ (finite_of_compact_of_discrete)
  set m : ℕ := Fintype.card ι with hm
  have hm0 : 0 < m := Fintype.card_pos_iff.2 ⟨ConnectedComponents.mk (Classical.arbitrary B)⟩
  -- their parametrisations
  have hpar : ∀ i : ι, ∃ (k : Torus ≃ₜ Torus) (c : C(Circle, B)),
      AreIsotopic (Homeomorph.refl Torus) k ∧ (∀ u, k (c u : Torus) = torusCurve p q u) ∧
      (∀ b : B, ConnectedComponents.mk b = i ↔ b ∈ range c) := fun i => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
    obtain ⟨hC, heq⟩ := hB x x.2
    obtain ⟨k, hk, hkC⟩ := (Quotient.exact heq :
      AreAmbientIsotopic (connectedComponentIn B (x : Torus)) (range (torusCurve p q)))
    change k '' connectedComponentIn B (x : Torus) = range (torusCurve p q) at hkC
    have hCx : connectedComponentIn B (x : Torus) = Subtype.val '' connectedComponent x :=
      connectedComponentIn_eq_image x.2
    have hmem : ∀ u, k.symm (torusCurve p q u) ∈ connectedComponentIn B (x : Torus) := fun u => by
      obtain ⟨y, hy, hyu⟩ := hkC.symm ▸ mem_range_self (f := torusCurve p q) u
      rwa [← hyu, k.symm_apply_apply]
    refine ⟨k, ⟨fun u => ⟨k.symm (torusCurve p q u), connectedComponentIn_subset _ _ (hmem u)⟩,
      by fun_prop⟩, hk, fun u => k.apply_symm_apply _, fun b => ⟨fun hb => ?_, ?_⟩⟩
    · obtain ⟨u, hu⟩ : k (b : Torus) ∈ range (torusCurve p q) := by
        rw [← hkC, hCx]
        exact ⟨b, ⟨b, ConnectedComponents.coe_eq_coe'.1 hb, rfl⟩, rfl⟩
      exact ⟨u, Subtype.ext (by
        show k.symm (torusCurve p q u) = _
        rw [hu, k.symm_apply_apply])⟩
    · rintro ⟨u, rfl⟩
      refine ConnectedComponents.coe_eq_coe'.2 ?_
      obtain ⟨b', hb', hbe⟩ := hCx ▸ hmem u
      convert hb'
      exact Subtype.ext hbe.symm
  choose k c hk hkc hcr using hpar
  have hci : ∀ i, Injective (c i) := fun i u v h => torusCurve_injective hpq (by
    rw [← hkc i u, h, hkc i v])
  have hcmk : ∀ i u, ConnectedComponents.mk (c i u) = i := fun i u => (hcr i _).2 ⟨u, rfl⟩
  -- the collars, stretched over the line
  let inI : ℝ → Ioo (-1 : ℝ) 1 := fun s =>
    ⟨projIcc (-((a + 3) / 4)) ((a + 3) / 4) (by linarith) s, by
      have := (projIcc (-((a + 3) / 4)) ((a + 3) / 4) (by linarith) s).2
      exact ⟨by linarith [this.1], by linarith [this.2]⟩⟩
  have hinIc : Continuous inI :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_projIcc) _
  have hinI : ∀ s ∈ Icc (-((a + 3) / 4)) ((a + 3) / 4), (inI s : ℝ) = s := fun s hs => by
    simp [inI, projIcc_of_mem _ hs]
  let j : ι → C(Circle × ℝ, Torus) := fun i =>
    ⟨fun x => e (c i x.1, inI x.2), he.continuous.comp
      (((c i).continuous.comp continuous_fst).prodMk (hinIc.comp continuous_snd))⟩
  have hjinj : ∀ i i' x x', x.2 ∈ Icc (-((a + 3) / 4)) ((a + 3) / 4) →
      x'.2 ∈ Icc (-((a + 3) / 4)) ((a + 3) / 4) → j i x = j i' x' → i = i' ∧ x = x' := by
    intro i i' x x' hx hx' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (he.injective h)
    have hii : i = i' := by rw [← hcmk i x.1, h1, hcmk]
    subst hii
    exact ⟨rfl, Prod.ext (hci i h1) (by rw [← hinI _ hx, ← hinI _ hx', h2])⟩
  -- one parallel copy becomes the curve
  set i₁ : ι := ConnectedComponents.mk (Classical.arbitrary B)
  set a' : ℝ := (a + 1) / 2 with hadef
  obtain ⟨S, hS, hSe⟩ := exists_isotopy_collar_slide (j i₁).continuous (a := a')
    (c := (a + 3) / 4) ⟨by linarith, by linarith⟩
    (fun x hx x' hx' h => (hjinj i₁ i₁ x x' hx.2 hx'.2 h).2) (by
      have : j i₁ '' (univ ×ˢ Ioo (-((a + 3) / 4)) ((a + 3) / 4)) =
          e '' ({b | ConnectedComponents.mk b = i₁} ×ˢ
            (Subtype.val ⁻¹' Ioo (-((a + 3) / 4)) ((a + 3) / 4))) := by
        ext y
        constructor
        · rintro ⟨x, ⟨-, hx⟩, rfl⟩
          refine ⟨(c i₁ x.1, inI x.2), ⟨hcmk i₁ x.1, ?_⟩, rfl⟩
          show (inI x.2 : ℝ) ∈ Ioo (-((a + 3) / 4)) ((a + 3) / 4)
          rwa [hinI _ (Ioo_subset_Icc_self hx)]
        · rintro ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩
          obtain ⟨u, rfl⟩ := (hcr i₁ b).1 hb
          exact ⟨(u, (t : ℝ)), ⟨trivial, ht⟩, congrArg (fun s => e (c i₁ u, s))
            (Subtype.ext (hinI _ (Ioo_subset_Icc_self ht)))⟩
      rw [this]
      exact he.isOpenMap _
        (((isOpen_discrete {i₁}).preimage ConnectedComponents.continuous_coe).prod
        (isOpen_Ioo.preimage continuous_subtype_val)))
  set ψ₀ : Torus ≃ₜ Torus := S.symm.trans (k i₁)
  have hψ₀ : AreIsotopic (Homeomorph.refl Torus) ψ₀ := by
    have := hS.symm_congr.trans_congr (hk i₁)
    rwa [show (Homeomorph.refl Torus).symm.trans (Homeomorph.refl Torus) = Homeomorph.refl Torus
      from Homeomorph.ext fun _ => rfl] at this
  have hje0 : ∀ i u, j i (u, 0) = (c i u : Torus) := fun i u => by
    show e (c i u, inI 0) = _
    rw [← he0 (c i u)]
    exact congrArg (fun s => e (c i u, s)) (Subtype.ext (hinI 0 ⟨by linarith, by linarith⟩))
  have hline : ∀ u, ψ₀ (j i₁ (u, a')) = torusCurve p q u := fun u => by
    show k i₁ (S.symm (j i₁ (u, a'))) = _
    rw [← hSe u, S.symm_apply_apply, hje0, hkc]
  -- the bands miss the curve, so they lift to the strip
  let band : ι → C(Circle × ℝ, Torus) := fun i => (ψ₀ : C(Torus, Torus)).comp ((j i).comp
    ⟨fun x => (x.1, a * (projIcc (-1 : ℝ) 1 (by norm_num) x.2 : ℝ)), by fun_prop⟩)
  have hain : ∀ s : ℝ, a * (projIcc (-1 : ℝ) 1 (by norm_num) s : ℝ) ∈ Icc (-a) a := fun s => by
    have := (projIcc (-1 : ℝ) 1 (by norm_num) s).2
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  have hsub : Icc (-a) a ⊆ Icc (-((a + 3) / 4)) ((a + 3) / 4) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hband : ∀ i x, band i x ∉ range (torusCurve p q) := fun i x => by
    rintro ⟨u, hu⟩
    rw [← hline u] at hu
    have h := hjinj i₁ i (u, a') _ ⟨by linarith, by linarith⟩ (hsub (hain x.2))
      (ψ₀.injective hu)
    have hlt := (hain x.2).2
    have : a' = a * (projIcc (-1 : ℝ) 1 (by norm_num) x.2 : ℝ) := congrArg Prod.snd h.2
    linarith
  choose E hEG hElev using fun i => exists_torusStripLift hpq hq (band i) (hband i)
  have hbandi : ∀ i i' x x', x.2 ∈ Icc (-1 : ℝ) 1 → x'.2 ∈ Icc (-1 : ℝ) 1 → E i x = E i' x' →
      i = i' ∧ x = x' := fun i i' x x' hx hx' h => by
    have h' := ψ₀.injective (show band i x = band i' x' by rw [← hEG, h, hEG])
    obtain ⟨rfl, h2⟩ := hjinj i i' _ _ (hsub (hain x.2)) (hsub (hain x'.2)) h'
    have h3 := congrArg Prod.snd h2
    simp only [ContinuousMap.coe_mk, projIcc_of_mem _ hx, projIcc_of_mem _ hx'] at h3
    exact ⟨rfl, Prod.ext (congrArg Prod.fst h2 :) (mul_left_cancel₀ ha.ne' h3)⟩
  have hband0 : ∀ i u, band i (u, 0) = ψ₀ (c i u) := fun i u => by
    show ψ₀ (j i (u, a * (projIcc (-1 : ℝ) 1 (by norm_num) (0 : ℝ) : ℝ))) = _
    rw [projIcc_of_mem _ (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1), mul_zero, hje0]
  have hEess : ∀ i, IsEssentialBand 0 1 (E i) := fun i =>
    { injOn := fun x hx x' hx' h => (hbandi i i x x' hx.2 hx'.2 h).2
      snd_mem := fun x _ => hElev i x
      not_nullhomotopic := fun hn => not_nullhomotopic_torusCurve (p := p) hq.ne' (by
        have h2 := (hn.comp_right ⟨torusStripMap p q, continuous_torusStripMap⟩).comp_right
          ((ψ₀.symm.trans (k i)) : C(Torus, Torus))
        convert h2 using 1
        refine ContinuousMap.ext fun u => ?_
        show _ = k i (ψ₀.symm (torusStripMap p q (E i (u, 0))))
        rw [hEG, hband0, ψ₀.symm_apply_apply, hkc]) }
  -- straighten in the strip
  have hw : 0 < a / m := div_pos ha (by exact_mod_cast hm0)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨Φ, hΦ1, hΦ0, hΦout, π', η, θ, hπ', hs⟩ := exists_straightening_family E hEess
    (fun i i' hii => disjoint_left.2 (by
      rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
      exact hii (hbandi i' i x' x hx'.2 hx.2 h).1.symm))
    (fun l => (l + 1 / 2) / m) (a / m) hw
    (fun l hl => by
      have hl' : (l : ℝ) + 1 ≤ m := by exact_mod_cast hl
      rw [← sub_div, ← add_div]
      exact ⟨div_pos (by linarith [Nat.cast_nonneg (α := ℝ) l]) hmR,
        (div_lt_one hmR).2 (by linarith)⟩)
    (fun l l' hll _ => by
      have hl' : (l : ℝ) + 1 ≤ l' := by exact_mod_cast hll
      rw [← sub_div, ← add_div]
      exact div_lt_div_of_pos_right (by linarith) hmR)
  obtain ⟨ψ₁, hψ₁, hψ₁e⟩ := exists_isotopy_torusStripMap hpq hq Φ hΦ1 hΦ0 hΦout
  obtain ⟨ζ, hζ⟩ := exists_torusStripMap_mul hpq hq
  -- the final rotation of the fibres
  set n : ℕ := r.den * m with hn
  have hn0 : 0 < n := Nat.mul_pos r.den_pos hm0
  have hnR : (n : ℝ) = (q : ℝ) * m := by simp [hn, hqdef]
  obtain ⟨h, hh⟩ := exists_circle_lift (d := fun x => β x - r * x - π / n) (by fun_prop)
    fun x => by simp only; rw [hβp]; ring
  obtain ⟨V, hV, hVe⟩ := exists_fibreRotation h
  set ψ : Torus ≃ₜ Torus := (ψ₀.trans ψ₁).trans V
  have hψiso : AreIsotopic (Homeomorph.refl Torus) ψ := by
    have := (hψ₀.trans_congr hψ₁).trans_congr hV
    rwa [show ((Homeomorph.refl Torus).trans (Homeomorph.refl Torus)).trans
      (Homeomorph.refl Torus) = Homeomorph.refl Torus from Homeomorph.ext fun _ => rfl] at this
  have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq.ne'
  have hmain : ∀ i u (t : Ioo (-1 : ℝ) 1), |(t : ℝ)| ≤ a → ψ (e (c i (θ i u), t)) =
      ((torusStripMap p q (u, π' i / m + η i * t / m)).1,
        (torusStripMap p q (u, π' i / m + η i * t / m)).2 *
          Circle.exp (h (u ^ q) + π / n)) := fun i u t ht => by
    have htm : (t : ℝ) / a ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, le_div_iff₀ ha, div_le_iff₀ ha]
      exact ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
    have hb : band i (θ i u, t / a) = ψ₀ (e (c i (θ i u), t)) := by
      show ψ₀ (e (c i (θ i u), inI (a * (projIcc (-1 : ℝ) 1 (by norm_num) ((t : ℝ) / a) : ℝ)))) = _
      rw [projIcc_of_mem _ htm]
      exact congrArg (fun s => ψ₀ (e (c i (θ i u), s))) (Subtype.ext (by
        rw [hinI _ (hsub (by rw [mul_div_cancel₀ _ ha.ne']; exact abs_le.1 ht)),
          mul_div_cancel₀ _ ha.ne']))
    have hin : E i (θ i u, t / a) ∈ cylinderBand 0 1 :=
      mem_cylinderBand.2 ⟨(hElev i _).1.le, (hElev i _).2.le⟩
    show V (ψ₁ (ψ₀ (e (c i (θ i u), t)))) = _
    rw [← hb, ← hEG, hψ₁e _ hin, (hs i).2.2 u _ htm, hVe]
    show ((torusStripMap p q (u, ((π' i : ℕ) + 1 / 2 : ℝ) / m + η i * (a / m) * ((t : ℝ) / a))).1,
      (torusStripMap p q (u, ((π' i : ℕ) + 1 / 2 : ℝ) / m + η i * (a / m) * ((t : ℝ) / a))).2 *
        Circle.exp (h (u ^ q))) = _
    rw [show ((π' i : ℕ) + 1 / 2 : ℝ) / m + η i * (a / m) * ((t : ℝ) / a) =
        (π' i / m + η i * t / m) + 1 / (2 * m) by field_simp; ring, torusStripMap_add]
    dsimp only
    rw [mul_assoc, ← Circle.exp_add]
    congr 3
    rw [hnR]
    field_simp
    ring
  refine ⟨n, hn0, ⟨m, rfl⟩, fun b => η (ConnectedComponents.mk b),
    (IsLocallyConstant.of_discrete η).comp_continuous ConnectedComponents.continuous_coe,
    fun b => (hs _).2.1, ψ, hψiso, Subset.antisymm ?_ ?_, fun b t ht => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    set i := ConnectedComponents.mk (⟨y, hy⟩ : B) with hi
    obtain ⟨v, hv⟩ := (hcr i ⟨y, hy⟩).1 rfl
    obtain ⟨u, rfl⟩ := (θ i).surjective v
    have := hmain i u ⟨0, by norm_num⟩ (by simp [ha.le])
    rw [he0, hv] at this
    rw [this]
    obtain ⟨ξ, rfl⟩ := Circle.exp_surjective u
    refine ⟨q * ξ, β (q * ξ) + π' i * (2 * π / n), ?_, (π' i : ℤ), by push_cast; ring⟩
    simp only [torusStripMap, ← Circle.exp_zsmul, zsmul_eq_mul, ← Circle.exp_add]
    congr 2
    rw [hh, hrq, hnR]
    field_simp
    ring
  · rintro _ ⟨x, v, rfl, l, hl⟩
    have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm0.ne'
    set l₁ := l % (m : ℤ)
    set l₂ := l / (m : ℤ)
    have hl₁ : 0 ≤ l₁ ∧ l₁ < m :=
      ⟨Int.emod_nonneg _ hmz, Int.emod_lt_of_pos _ (by exact_mod_cast hm0)⟩
    obtain ⟨i, hi⟩ : ∃ i, π' i = l₁.toNat := by
      have hbij : Bijective fun i => (⟨π' i, (hs i).1⟩ : Fin m) :=
        (Fintype.bijective_iff_injective_and_card _).2
          ⟨fun i i' h => hπ' (Fin.mk.inj_iff.1 h), by simp [hm]⟩
      obtain ⟨i, hi⟩ := hbij.2 ⟨l₁.toNat, by omega⟩
      exact ⟨i, congrArg Fin.val hi⟩
    set u := Circle.exp (x / q) * ζ ^ l₂
    refine ⟨(c i (θ i u) : Torus), (c i (θ i u)).2, ?_⟩
    have := hmain i u ⟨0, by norm_num⟩ (by simp [ha.le])
    rw [he0] at this
    rw [this]
    simp only [mul_zero, zero_div, add_zero]
    have hul : (π' i : ℝ) / m + l₂ = l / m := by
      have h1 : (π' i : ℝ) = l₁ := by rw [hi]; exact_mod_cast Int.toNat_of_nonneg hl₁.1
      have h2 : (l₁ : ℝ) + m * l₂ = l := by
        exact_mod_cast (show l % (m : ℤ) + m * (l / (m : ℤ)) = l by rw [Int.emod_def]; ring)
      rw [h1]
      field_simp
      linarith
    rw [hζ, hul]
    have hu1 : u ^ q = Circle.exp x := by
      have := congrArg Prod.fst (hζ (Circle.exp (x / q)) 0 l₂)
      simp only [torusStripMap] at this
      rw [this, ← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hqR]
    rw [hu1, hh]
    simp only [torusStripMap, ← Circle.exp_zsmul, zsmul_eq_mul, ← Circle.exp_add]
    refine Prod.ext (by rw [mul_div_cancel₀ _ hqR]) (congrArg Circle.exp ?_)
    rw [hrq, eq_add_of_sub_eq hl, hnR]
    field_simp
    ring
  · set i := ConnectedComponents.mk b with hi
    obtain ⟨v, hv⟩ := (hcr i b).1 rfl
    obtain ⟨u, rfl⟩ := (θ i).surjective v
    have h1 := hmain i u t ht
    have h0 := hmain i u ⟨0, by norm_num⟩ (by simp [ha.le])
    rw [hv] at h1
    rw [he0, hv] at h0
    rw [h1, h0]
    simp only [mul_zero, zero_div, add_zero]
    rw [torusStripMap_add]
    refine Prod.ext rfl ?_
    dsimp only
    rw [mul_right_comm, ← hi]
    congr 1
    congr 1
    rw [hnR]
    field_simp

end Canon

end
