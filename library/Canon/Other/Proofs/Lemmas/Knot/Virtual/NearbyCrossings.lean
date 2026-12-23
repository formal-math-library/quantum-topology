import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.GenericTimes

/-!
# The crossings of a moving link that nearby times share

Off some periodic windows of parameters a moving link projects in general position. Its crossings
there are then followed through a short time: they keep their marks, their order on the circles
and which branch is higher, and every other crossing has both of its branches inside the windows.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M} {p : M → F}
  {A : FibreAtlas I J hM o p}

namespace SurfaceFamily

variable {G : SurfaceFamily A} {τ₀ : ℝ}

omit [FiniteDimensional ℝ E] [T2Space F] in
/-- The mark of a transversal crossing stays while the crossing is followed. -/
theorem eventually_isMarkedAt_iff (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) {a c : Fin G.numComponents × ℝ}
    (hm : G.IsMeeting τ₀ a c) (hli : LinearIndependent ℝ ![G.velocity τ₀ a, G.velocity τ₀ c])
    {U V : ℝ → ℝ} (hUc : ContinuousAt U τ₀) (hVc : ContinuousAt V τ₀) (hU : U τ₀ = a.2)
    (hV : V τ₀ = c.2) :
    ∀ᶠ τ in 𝓝 τ₀, G.IsMeeting τ (a.1, U τ) (c.1, V τ) →
      (G.IsMarkedAt τ (a.1, U τ) (c.1, V τ) ↔ G.IsMarkedAt τ₀ a c) := by
  set b := G.shadow a.1 (τ₀, a.2)
  have hu : G.shadow a.1 (τ₀, a.2) ∈ A.base b := A.mem_base b
  have hv : G.shadow c.1 (τ₀, c.2) ∈ A.base b := hm.1 ▸ hu
  have hcont : ∀ (i : Fin G.numComponents) (T : ℝ → ℝ) (t : ℝ), T τ₀ = t → ContinuousAt T τ₀ →
      G.shadow i (τ₀, t) ∈ A.base b →
      ContinuousAt (fun τ => partialParam (G.plane b i) (τ, T τ)) τ₀ ∧
        ContinuousAt (fun τ => G.height b i (τ, T τ)) τ₀ := fun i T t ht hT hx => by
    rw [← ht] at hx
    have hd : ContDiffAt ℝ 1 (G.plane b i) (τ₀, T τ₀) :=
      (G.contDiffAt_plane hx).of_le (by exact_mod_cast le_top)
    have hc : ContinuousAt (fun q => partialParam (G.plane b i) q) (τ₀, T τ₀) :=
      (hd.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    exact ⟨hc.comp (f := fun τ => (τ, T τ)) (continuousAt_id.prodMk hT),
      (A.contMDiffAt_height hx).continuousAt.comp (f := fun τ => G.curve i (τ, T τ))
        ((G.contMDiff i).continuous.continuousAt.comp (f := fun τ => (τ, T τ))
          (continuousAt_id.prodMk hT))⟩
  obtain ⟨hpu, hhu⟩ := hcont a.1 U a.2 hU hUc hu
  obtain ⟨hpv, hhv⟩ := hcont c.1 V c.2 hV hVc hv
  let P : ℝ → ℝ := fun τ =>
    Link.planeCross (partialParam (G.plane b a.1) (τ, U τ))
        (partialParam (G.plane b c.1) (τ, V τ)) *
      (G.height b a.1 (τ, U τ) - G.height b c.1 (τ, V τ))
  have hP : ContinuousAt P τ₀ :=
    ((hpu.fst.mul hpv.snd).sub (hpu.snd.mul hpv.fst)).mul (hhu.sub hhv)
  have hne : P τ₀ ≠ 0 := by
    simp only [P, hU, hV]
    refine mul_ne_zero ?_ (sub_ne_zero.2 fun he => hm.2 ?_)
    · rw [G.partialParam_plane hu, G.partialParam_plane hv, ← hm.1]
      exact fun he => (A.coordCross_eq_zero_iff hu _ _).1 he hli
    · refine G.injective τ₀ hτ₀ _ _ _ _ ?_
      rw [← A.point_height b (G.curve a.1 (τ₀, a.2)) hu,
        ← A.point_height b (G.curve c.1 (τ₀, c.2)) hv]
      exact congrArg₂ (A.point b) hm.1 he
  have hbase : ∀ᶠ τ in 𝓝 τ₀, G.shadow a.1 (τ, U τ) ∈ A.base b :=
    ((G.contMDiff_shadow a.1).continuous.continuousAt.comp (f := fun τ => (τ, U τ))
      (continuousAt_id.prodMk hUc)).preimage_mem_nhds
        ((A.isOpen_base b).mem_nhds (by rw [comp_apply, hU]; exact hu))
  have hsign : ∀ᶠ τ in 𝓝 τ₀, (0 < P τ ↔ 0 < P τ₀) := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · filter_upwards [hP.eventually (gt_mem_nhds hl)] with τ hτ
      exact iff_of_false (not_lt.2 hτ.le) (not_lt.2 hl.le)
    · filter_upwards [hP.eventually (lt_mem_nhds hl)] with τ hτ
      exact iff_of_true hτ hl
  filter_upwards [hbase, hsign] with τ hb hs hmτ
  rw [G.isMarkedAt_iff hmτ hb, G.isMarkedAt_iff hm hu]
  simpa only [P, hU, hV] using hs

/-- Crossings off windows are followed. The function `ℓ`, which tells apart the points over one
point of the surface, says which branch is higher. -/
theorem exists_nearby_crossings {ℓ : M → ℝ} (hℓ : Continuous ℓ)
    (hℓinj : ∀ y y', p y = p y' → ℓ y = ℓ y' → y = y') (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    (W : Fin G.numComponents → Set ℝ) (hW : ∀ i, IsOpen (W i))
    (hWper : ∀ i, ∀ t ∈ W i, ∀ k : ℤ, t + k ∈ W i)
    (hgen : G.IsGenericOn τ₀ {a | a.2 ∉ W a.1})
    (hin : ∀ a b, G.IsMeeting τ₀ a b → a.2 ∈ closure (W a.1) → a.2 ∈ W a.1 ∧ b.2 ∈ W b.1) :
    ∃ (C : Type) (_ : Fintype C) (P : ℝ → C × Bool → Fin G.numComponents × ℝ) (s : C → Bool),
      (∀ τ x, (P τ x).1 = (P τ₀ x).1) ∧ (∀ x, ContinuousAt (fun τ => (P τ x).2) τ₀) ∧
      ∀ᶠ τ in 𝓝 τ₀,
        (∀ c, G.IsMeeting τ (P τ (c, true)) (P τ (c, false))) ∧
        (∀ c, ℓ (G.curve (P τ (c, false)).1 (τ, (P τ (c, false)).2)) <
          ℓ (G.curve (P τ (c, true)).1 (τ, (P τ (c, true)).2))) ∧
        (∀ c, s c = true ↔ G.IsMarkedAt τ (P τ (c, true)) (P τ (c, false))) ∧
        (∀ x y, SameParam (P τ x) (P τ y) → x = y) ∧
        (∀ x y, (P τ₀ x).1 = (P τ₀ y).1 → x ≠ y →
          ⌊(P τ y).2 - (P τ x).2⌋ = ⌊(P τ₀ y).2 - (P τ₀ x).2⌋) ∧
        (∀ x, (P τ x).2 ∉ closure (W (P τ x).1)) ∧
        ∀ u v, G.IsMeeting τ u v →
          (∃ c β, SameParam (P τ (c, β)) u ∧ SameParam (P τ (c, !β)) v) ∨
            u.2 ∈ W u.1 ∧ v.2 ∈ W v.1 := by
  classical
  set S : Set (Fin G.numComponents × ℝ) := {a | a.2 ∉ W a.1}
  have hS : IsClosed S := by
    rw [← isOpen_compl_iff]
    refine isOpen_prod_iff.2 fun i t (ht : ¬ t ∉ W i) =>
      ⟨{i}, W i, isOpen_discrete _, hW i, rfl, not_not.1 ht, ?_⟩
    rintro ⟨j, u⟩ ⟨hj, hu⟩
    rw [mem_singleton_iff] at hj
    subst hj
    exact fun h => h hu
  have hper : ∀ a ∈ S, ∀ k : ℤ, (a.1, a.2 + k) ∈ S := fun a ha k hk =>
    ha (by simpa using hWper _ _ hk (-k))
  obtain ⟨C, hC, a₁, hmem₁, hmeet₁, hlist₁, hinj₁⟩ := hgen.exists_crossingList hτ₀ hS hper
  -- the higher branch is named first
  let f : C → Bool → Bool := fun c β =>
    if ℓ (G.curve (a₁ (c, false)).1 (τ₀, (a₁ (c, false)).2)) <
      ℓ (G.curve (a₁ (c, true)).1 (τ₀, (a₁ (c, true)).2)) then β else !β
  let a : C × Bool → Fin G.numComponents × ℝ := fun x => a₁ (x.1, f x.1 x.2)
  have hf : ∀ c, f c (f c true) = true ∧ f c (f c false) = false ∧ f c false = !f c true :=
    fun c => by simp only [f]; split_ifs <;> decide
  have hmem : ∀ x, a x ∈ S := fun x => hmem₁ _
  have hlt : ∀ c, ℓ (G.curve (a (c, false)).1 (τ₀, (a (c, false)).2)) <
      ℓ (G.curve (a (c, true)).1 (τ₀, (a (c, true)).2)) := fun c => by
    simp only [a, f]
    split_ifs with h
    · exact h
    · refine (not_lt.1 h).lt_of_ne fun he => (hmeet₁ c).2 (G.injective τ₀ hτ₀ _ _ _ _ ?_)
      exact hℓinj _ _ (hmeet₁ c).1 (by simpa using he)
  have hmeet : ∀ c β, G.IsMeeting τ₀ (a (c, β)) (a (c, !β)) := fun c β => by
    simp only [a, f]
    cases β <;> split_ifs <;> first | exact hmeet₁ c | exact (hmeet₁ c).symm
  have hlist : ∀ u ∈ S, ∀ v ∈ S, G.IsMeeting τ₀ u v →
      ∃ c β, SameParam (a (c, β)) u ∧ SameParam (a (c, !β)) v := fun u hu v hv hm => by
    obtain ⟨c, β, h₁, h₂⟩ := hlist₁ u hu v hv hm
    refine ⟨c, f c β, ?_, ?_⟩
    · have : f c (f c β) = β := by cases β <;> simp [(hf c).1, (hf c).2.1]
      simpa [a, this] using h₁
    · have : f c (!f c β) = !β := by
        cases β <;> simp only [f] <;> split_ifs <;> rfl
      simpa [a, this] using h₂
  have hinj : ∀ x y, SameParam (a x) (a y) → x = y := fun x y hxy => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hinj₁ _ _ hxy)
    obtain ⟨c, β⟩ := x
    obtain ⟨d, γ⟩ := y
    simp only at h₁ h₂
    subst h₁
    simp only [f] at h₂
    split_ifs at h₂ <;> simp_all
  have hout : ∀ x, (a x).2 ∉ closure (W (a x).1) := fun ⟨c, β⟩ h =>
    hmem (c, β) (hin _ _ (hmeet c β) h).1
  choose U V hU hV hUd hVd hUV huniq using fun c =>
    exists_meeting_track hτ₀ (hmeet c true).1
      (hgen.transverse _ (hmem _) _ (hmem _) (hmeet c true))
  let P : ℝ → C × Bool → Fin G.numComponents × ℝ := fun τ x =>
    ((a x).1, if x.2 then U x.1 τ else V x.1 τ)
  have hP₀ : ∀ x, P τ₀ x = a x := by
    rintro ⟨c, _ | _⟩
    exacts [Prod.ext rfl (hV c), Prod.ext rfl (hU c)]
  have hPc : ∀ x, ContinuousAt (fun τ => (P τ x).2) τ₀ := by
    rintro ⟨c, _ | _⟩
    exacts [(hVd c).continuousAt, (hUd c).continuousAt]
  refine ⟨C, hC, P, fun c => decide (G.IsMarkedAt τ₀ (a (c, true)) (a (c, false))),
    fun _ _ => rfl, hPc, ?_⟩
  have hdist : ∀ᶠ τ in 𝓝 τ₀, ∀ x y, (a x).1 = (a y).1 → x ≠ y →
      ⌊(P τ y).2 - (P τ x).2⌋ = ⌊(a y).2 - (a x).2⌋ ∧
        ∀ k : ℤ, (P τ y).2 ≠ (P τ x).2 + k := by
    refine eventually_all.2 fun x => eventually_all.2 fun y => ?_
    by_cases h : (a x).1 = (a y).1 ∧ x ≠ y
    swap
    · exact .of_forall fun τ h₁ h₂ => absurd ⟨h₁, h₂⟩ h
    set d := (a y).2 - (a x).2
    have hd : (⌊d⌋ : ℝ) < d := (Int.floor_le d).lt_of_ne fun he =>
      h.2 (hinj x y ⟨h.1, ⌊d⌋, by simp only [d] at he ⊢; linarith⟩)
    have hc : Tendsto (fun τ => (P τ y).2 - (P τ x).2) (𝓝 τ₀) (𝓝 d) := by
      have := ((hPc y).sub (hPc x)).tendsto
      simp only [Pi.sub_apply, hP₀] at this
      exact this
    filter_upwards [hc.eventually (Ioo_mem_nhds hd (Int.lt_floor_add_one d))] with τ hτ _ _
    refine ⟨Int.floor_eq_iff.2 ⟨hτ.1.le, hτ.2⟩, fun k hk => ?_⟩
    have h₁ : (⌊d⌋ : ℝ) < (k : ℝ) := by linarith [hτ.1]
    have h₂ : (k : ℝ) < ((⌊d⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith [hτ.2]
    rw [Int.cast_lt] at h₁ h₂
    omega
  have havoid : ∀ᶠ τ in 𝓝 τ₀, ∀ x, (P τ x).2 ∉ closure (W (P τ x).1) :=
    eventually_all.2 fun x => (hPc x).eventually (p := (· ∉ closure (W (a x).1)))
      (isClosed_closure.isOpen_compl.eventually_mem (by
        simp only [hP₀]
        exact hout x))
  have horder : ∀ᶠ τ in 𝓝 τ₀, ∀ c,
      ℓ (G.curve (P τ (c, false)).1 (τ, (P τ (c, false)).2)) <
        ℓ (G.curve (P τ (c, true)).1 (τ, (P τ (c, true)).2)) := by
    refine eventually_all.2 fun c => ?_
    have hc : ∀ x, ContinuousAt (fun τ => ℓ (G.curve (a x).1 (τ, (P τ x).2))) τ₀ := fun x =>
      hℓ.continuousAt.comp (f := fun τ => G.curve (a x).1 (τ, (P τ x).2))
        ((G.contMDiff _).continuous.continuousAt.comp (f := fun τ => (τ, (P τ x).2))
          (continuousAt_id.prodMk (hPc x)))
    exact (hc (c, false)).eventually_lt (hc (c, true)) (by simpa [hP₀] using hlt c)
  have hmark : ∀ᶠ τ in 𝓝 τ₀, ∀ c, G.IsMeeting τ (P τ (c, true)) (P τ (c, false)) →
      (G.IsMarkedAt τ (P τ (c, true)) (P τ (c, false)) ↔
        G.IsMarkedAt τ₀ (a (c, true)) (a (c, false))) :=
    eventually_all.2 fun c => eventually_isMarkedAt_iff hτ₀ (hmeet c true)
      (hgen.transverse _ (hmem _) _ (hmem _) (hmeet c true)) (hUd c).continuousAt
      (hVd c).continuousAt (hU c) (hV c)
  -- every meeting is one of those followed or lies in the windows
  let Q : ℝ → Fin G.numComponents × ℝ → Fin G.numComponents × ℝ → Prop := fun τ u v =>
    G.IsMeeting τ u v → (∃ c β, SameParam (P τ (c, β)) u ∧ SameParam (P τ (c, !β)) v) ∨
      u.2 ∈ W u.1 ∧ v.2 ∈ W v.1
  have hbox : ∀ᶠ τ in 𝓝 τ₀, ∀ i j, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      Q τ (i, w.1) (j, w.2) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun w _ => ?_
    obtain ⟨s, t⟩ := w
    have hboth : s ∈ W i → t ∈ W j →
        ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, s, t), Q z.1 (i, z.2.1) (j, z.2.2) := fun hs ht => by
      filter_upwards [prod_mem_nhds univ_mem
        (prod_mem_nhds ((hW i).mem_nhds hs) ((hW j).mem_nhds ht))] with z hz _
      exact .inr hz.2
    by_cases heq : G.shadow i (τ₀, s) = G.shadow j (τ₀, t)
    swap
    · have c₁ : Continuous fun z : ℝ × ℝ × ℝ => G.shadow i (z.1, z.2.1) :=
        (G.contMDiff_shadow i).continuous.comp (by fun_prop)
      have c₂ : Continuous fun z : ℝ × ℝ × ℝ => G.shadow j (z.1, z.2.2) :=
        (G.contMDiff_shadow j).continuous.comp (by fun_prop)
      filter_upwards [(isOpen_ne_fun c₁ c₂).mem_nhds heq] with z hz hm
      exact absurd hm.1 hz
    by_cases hst : SameParam (i, s) (j, t)
    · by_cases hs : s ∈ W i
      · refine hboth hs ?_
        obtain ⟨hij, k, hk⟩ := hst
        simp only at hij hk
        subst hij hk
        exact hWper i s hs k
      · exact (eventually_not_isMeeting hτ₀ (hgen.immersed (i, s) hs) hst).mono
          fun _ hz hm => absurd hm hz
    by_cases hs : s ∈ closure (W i)
    · exact hboth (hin (i, s) (j, t) ⟨heq, hst⟩ hs).1 (hin (i, s) (j, t) ⟨heq, hst⟩ hs).2
    have hsW : (i, s) ∈ S := fun h => hs (subset_closure h)
    have htW : (j, t) ∈ S := fun h =>
      hs (subset_closure (hin (j, t) (i, s) ⟨heq.symm, fun h' => hst h'.symm⟩
        (subset_closure h)).2)
    obtain ⟨c, β, ⟨h₁, k, hk⟩, h₂, m, hm⟩ := hlist _ hsW _ htW ⟨heq, hst⟩
    simp only at h₁ hk h₂ hm
    have hev : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, (a (c, β)).2, (a (c, !β)).2),
        G.shadow (a (c, β)).1 (z.1, z.2.1) = G.shadow (a (c, !β)).1 (z.1, z.2.2) →
          z.2.1 = (P z.1 (c, β)).2 ∧ z.2.2 = (P z.1 (c, !β)).2 := by
      cases β
      · have hswap : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.2, z.2.1))
            (𝓝 (τ₀, (a (c, false)).2, (a (c, true)).2))
            (𝓝 (τ₀, (a (c, true)).2, (a (c, false)).2)) :=
          (show Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.2, z.2.1) by fun_prop).tendsto _
        filter_upwards [hswap.eventually (huniq c)] with z hz he
        exact (hz he.symm).symm
      · exact huniq c
    have hmap : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1 - (k : ℝ), z.2.2 - (m : ℝ)))
        (𝓝 (τ₀, s, t)) (𝓝 (τ₀, (a (c, β)).2, (a (c, !β)).2)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp [hk, hm])
    filter_upwards [hmap.eventually hev] with z hz hmz
    obtain ⟨e₁, e₂⟩ := hz (by
      rw [h₁, h₂, ← G.shadow_add_int i z.1 (z.2.1 - k) k, ← G.shadow_add_int j z.1 (z.2.2 - m) m,
        sub_add_cancel, sub_add_cancel]
      exact hmz.1)
    exact .inl ⟨c, β, ⟨h₁, k, by simp only [← e₁, sub_add_cancel]⟩,
      h₂, m, by simp only [← e₂, sub_add_cancel]⟩
  filter_upwards [eventually_all.2 hUV, hdist, havoid, horder, hmark, hbox]
    with τ hUVτ hdτ haτ hoτ hmτ hbτ
  have hPinj : ∀ x y, SameParam (P τ x) (P τ y) → x = y := fun x y ⟨h₁, k, hk⟩ =>
    by_contra fun hne => (hdτ x y h₁ hne).2 k hk
  have hmeetτ : ∀ c, G.IsMeeting τ (P τ (c, true)) (P τ (c, false)) := fun c =>
    ⟨hUVτ c, fun h => by simpa using hPinj _ _ h⟩
  refine ⟨hmeetτ, hoτ, fun c => ?_, hPinj,
    fun x y hxy hne => by rw [hP₀, hP₀]; exact (hdτ x y (by simpa [hP₀] using hxy) hne).1,
    haτ, fun u v hm => ?_⟩
  · rw [decide_eq_true_iff]
    exact (hmτ c (hmeetτ c)).symm
  · obtain ⟨i, s⟩ := u
    obtain ⟨j, t⟩ := v
    have hu : SameParam (i, Int.fract s) (i, s) := ⟨rfl, ⌊s⌋, (Int.fract_add_floor s).symm⟩
    have hv : SameParam (j, Int.fract t) (j, t) := ⟨rfl, ⌊t⌋, (Int.fract_add_floor t).symm⟩
    have hI : ∀ x : ℝ, Int.fract x ∈ Icc (0 : ℝ) 1 := fun x =>
      ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    rcases hbτ i j (Int.fract s, Int.fract t) ⟨hI s, hI t⟩ (hm.congr hu.symm hv.symm) with
      ⟨c, β, h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨c, β, h₁.trans hu, h₂.trans hv⟩
    · exact .inr ⟨by simpa [Int.fract_add_floor] using hWper i _ h₁ ⌊s⌋,
        by simpa [Int.fract_add_floor] using hWper j _ h₂ ⌊t⌋⟩

end SurfaceFamily

end Canon
