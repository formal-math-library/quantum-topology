/-
Cocycles with a given dual chain.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.ConeExtension
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.DualChain

/-!
# Cocycles dual to cycles

A cycle on a coloured 2-dimensional set `A` of vertices in an oriented 4-complex has a dual
cocycle, supported next to `A`, if classes on the links of its vertices of colours `1` and `0`
are detected by their sums, as on spheres.  It is built over the colours from `2` down to `0`.

## Main results

* `SimplicialCochain.exists_dualCocycle`: the cocycle.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex Equiv

namespace SimplicialCochain

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}
  {hK : K.faces.Finite} {col : E → Fin 5} {A : Set E} {ω : K.Orientation 4}

/-- The primitives of a zero cocycle round the triangles: `c` times the edge `(v 3, v 4)`. -/
def edgePrimitive (c : ℝ) (v : Fin 5 → E) : (Fin 2 → E) → ℝ :=
  alternation fun w => if w = ![v 3, v 4] then 2 * c else 0

omit [AddCommGroup E] [Module ℝ E] in
theorem edgePrimitive_apply (c : ℝ) {v : Fin 5 → E} {x : Fin 2 → E}
    (hx : ![x 1, x 0] ≠ ![v 3, v 4]) :
    edgePrimitive c v x = if x = ![v 3, v 4] then c else 0 := by
  have hu : (univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by decide
  rw [edgePrimitive, alternation, hu, sum_insert (by decide), sum_singleton]
  rw [Perm.sign_swap (by decide), show x ∘ ⇑(swap (0 : Fin 2) 1) = ![x 1, x 0] by
    funext k; fin_cases k <;> rfl, if_neg hx, Perm.coe_one, Function.comp_id]
  split_ifs <;> simp [Nat.factorial]

variable (hinj : ∀ s ∈ K.faces, Set.InjOn col s)
  (hdown : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, col x < col y → y ∈ A → x ∈ A)
  (hAcol : ∀ x ∈ A, col x ≤ 2) (hbdry : ∀ s ∈ (K.boundary 4).faces, ∀ x ∈ s, x ∉ A)
  (hpick : ∀ σ ∈ A, col σ = 2 → ∃ v, K.IsOrderedFace v ∧ col ∘ v = id ∧ v 2 = σ)
  (hrigid : ∀ m : (Fin 3 → E) → ℝ,
    (∀ j : Fin 3, j ≠ 2 → ∀ g : Fin 2 → E,
      ∑ t ∈ fronts hK col A with t ∘ j.succAbove = g, m t = 0) →
    (∀ σ ∈ A, col σ = 2 → ∃ t ∈ fronts hK col A, t 2 = σ ∧ m t = 0) →
      ∀ t ∈ fronts hK col A, m t = 0)
  {n : (Fin 3 → E) → ℝ} (hn : IsFrontCycle (fronts hK col A) n)
include hinj hdown hAcol hbdry hpick hrigid hn

/-- The cocycle next to the triangles of `A`. -/
theorem exists_triangleStage :
    ∃ φ₁ : (Fin 3 → E) → ℝ, IsAlternating φ₁ ∧
      (∀ u, φ₁ u ≠ 0 → K.IsOrderedFace u ∧ ∀ i, u i ∈ {x | x ∈ A → col x = 2}) ∧
      (∀ u, K.IsOrderedFace u → (∀ i, u i ∈ {x | x ∈ A → col x = 2}) →
        coboundary E 2 φ₁ u = 0) ∧
      (∀ u, (∀ i, u i ∉ A) → φ₁ u = 0) ∧
      ∀ t ∈ fronts hK col A, dualChain hK ω.toFun col φ₁ t = n t := by
  classical
  choose pick hp₁ hp₂ hp₃ using hpick
  let g₂ : E → (Fin 2 → E) → ℝ := fun σ => if h : σ ∈ A ∧ col σ = 2 then
    edgePrimitive (n ![pick σ h.1 h.2 0, pick σ h.1 h.2 1, pick σ h.1 h.2 2] *
      ω.toFun (pick σ h.1 h.2)) (pick σ h.1 h.2) else 0
  have hg₂ : ∀ a, IsAlternating (g₂ a) := fun a => by
    simp only [g₂]
    split_ifs
    · exact isAlternating_alternation _
    · exact fun _ _ => by simp
  set V₃ : Set E := Aᶜ with hV₃
  set P₂ : Set E := {x | x ∈ A ∧ col x = 2} with hP₂
  set φ₁ := coneExtend K V₃ P₂ (0 : (Fin 3 → E) → ℝ) g₂ with hφ₁
  have hd₂ : ∀ x ∈ V₃, x ∉ P₂ := fun x hx h => hx h.1
  have ha₁ : IsAlternating φ₁ :=
    isAlternating_coneExtend (fun v π => by simp) hg₂
  have hs₁ : ∀ u, φ₁ u ≠ 0 → K.IsOrderedFace u ∧ ∀ i, u i ∈ V₃ ∪ P₂ := fun u hu =>
    of_coneExtend_ne_zero (fun v h => absurd rfl h) hu
  have hv₁ : ∀ u, (∀ i, u i ∉ A) → φ₁ u = 0 := fun u hu =>
    (coneExtend_of_mem hd₂ hu).trans rfl
  have hc₁ : ∀ u : Fin 4 → E, K.IsOrderedFace u → (∀ i, u i ∈ V₃ ∪ P₂) →
      coboundary E 2 φ₁ u = 0 := fun u hu huV =>
    coboundary_coneExtend (φ := (0 : (Fin 3 → E) → ℝ)) (fun v π => by simp) hg₂ hd₂
      (fun v h => absurd rfl h) (fun s hs x hx y hy hx' hy' => hinj s hs hx hy (hx'.2.trans hy'.2.symm)) (fun _ _ _ => by simp)
      (fun a ha h hl => by
        exfalso
        have hi := injective_col_comp hinj hl.1
        have hbig : ∀ i, col (h i) = 3 ∨ col (h i) = 4 := fun i => by
          have h2 : col (h i) ≠ 2 := fun e => absurd
            (hi (show (col ∘ (Fin.cons a h : Fin 4 → E)) i.succ =
              (col ∘ (Fin.cons a h : Fin 4 → E)) 0 by simp [e, ha.2])) (Fin.succ_ne_zero i)
          have h3 : ¬col (h i) < 2 := fun e => hl.2 i
            (hdown _ hl.1.2 (h i) (mem_image.2 ⟨i.succ, mem_univ _, by simp⟩) a
              (mem_image.2 ⟨0, mem_univ _, by simp⟩) (by rwa [ha.2]) ha.1)
          omega
        have hne : ∀ i j : Fin 3, i ≠ j → col (h i) ≠ col (h j) := fun i j hij e =>
          hij (Fin.succ_injective _ (hi (show (col ∘ (Fin.cons a h : Fin 4 → E)) i.succ =
              (col ∘ (Fin.cons a h : Fin 4 → E)) j.succ by simpa using e)))
        have := hne 0 1 (by decide)
        have := hne 0 2 (by decide)
        have := hne 1 2 (by decide)
        have := hbig 0
        have := hbig 1
        have := hbig 2
        omega) hu huV
  have hm₁ : φ₁ ∈ cochains K (K.boundary 4) 2 :=
    ⟨ha₁, fun u hu => by_contra fun h => hu (hs₁ u h).1,
      fun u hu => hv₁ u fun i => hbdry _ hu.2 _ (by simp)⟩
  have hval : ∀ t ∈ fronts hK col A, dualChain hK ω.toFun col φ₁ t = n t := by
    intro t ht
    refine sub_eq_zero.1 (hrigid (fun t => dualChain hK ω.toFun col φ₁ t - n t)
      (fun j hj g => ?_) (fun σ hσ hσ2 => ?_) t ht)
    · rw [sum_sub_distrib, sum_dualChain_eq_zero hdown hv₁ hinj hm₁ j g (fun e => absurd e hj),
        hn j g, sub_zero]
    · set v := pick σ hσ hσ2
      have hvc : ∀ i, col (v i) = i := fun i => congrFun (hp₂ σ hσ hσ2) i
      have hv2 : v 2 = σ := hp₃ σ hσ hσ2
      have hvA : ∀ i ≤ (2 : Fin 5), v i ∈ A := fun i hi => by
        rcases hi.eq_or_lt with rfl | hlt
        · rwa [hv2]
        · exact hdown _ (hp₁ σ hσ hσ2).2 (v i) (by simp [v]) σ
            (mem_image.2 ⟨2, mem_univ _, hv2⟩) (by rw [hvc, hσ2]; exact hlt) hσ
      have htf : ![v 0, v 1, v 2] ∈ fronts hK col A := by
        refine mem_fronts.2 ⟨?_, fun i => ?_⟩
        · convert isOrderedFace_comp (hp₁ σ hσ hσ2) (e := (![0, 1, 2] : Fin 3 → Fin 5))
            (by decide) using 1
          funext i; fin_cases i <;> rfl
        · fin_cases i <;>
            exact ⟨hvA _ (by decide), by simp [hvc]⟩
      refine ⟨_, htf, hp₃ σ hσ hσ2, sub_eq_zero.2 ?_⟩
      rw [dualChain, sum_eq_single v]
      · have hl : IsLinkListing K V₃ (v 2) ![v 3, v 4] := by
          refine ⟨?_, fun i => ?_⟩
          · convert isOrderedFace_comp (hp₁ σ hσ hσ2) (e := (![2, 3, 4] : Fin 3 → Fin 5))
              (by decide) using 1
            funext i; fin_cases i <;> rfl
          · fin_cases i <;> exact fun h => absurd (hAcol _ h) (by simp [hvc])
        rw [hφ₁, show (![v 2, v 3, v 4] : Fin 3 → E) = Fin.cons (v 2) ![v 3, v 4] from rfl,
          coneExtend_cons (φ := (0 : (Fin 3 → E) → ℝ)) hd₂ (fun v h => absurd rfl h)
            (show v 2 ∈ P₂ from ⟨hvA 2 le_rfl, hvc 2⟩) hl]
        have hne : ![v 4, v 3] ≠ ![v 3, v 4] := fun h =>
          absurd ((hp₁ σ hσ hσ2).1 (congrFun h 0)) (by decide)
        rw [show g₂ (v 2) = edgePrimitive (n ![v 0, v 1, v 2] * ω.toFun v) v from
            (congrArg g₂ hv2).trans (dif_pos ⟨hσ, hσ2⟩),
          edgePrimitive_apply _ (by simpa using hne), if_pos rfl]
        rcases ω.toFun_eq_one_or _ (hp₁ σ hσ hσ2) with e | e <;> simp [v, e]
      · intro w hw hwv
        simp only [mem_filter, mem_listings] at hw
        obtain ⟨hwf, hwc, hwt⟩ := hw
        have hw2 : w 2 = σ := (congrFun hwt 2).trans (hp₃ σ hσ hσ2)
        have hl : IsLinkListing K V₃ (w 2) ![w 3, w 4] := by
          refine ⟨?_, fun i => ?_⟩
          · convert isOrderedFace_comp hwf (e := (![2, 3, 4] : Fin 3 → Fin 5)) (by decide) using 1
            funext i; fin_cases i <;> rfl
          · have hc : ∀ i, col (w i) = i := fun i => congrFun hwc i
            fin_cases i <;> exact fun h => absurd (hAcol _ h) (by simp [hc])
        rw [hφ₁, show (![w 2, w 3, w 4] : Fin 3 → E) = Fin.cons (w 2) ![w 3, w 4] from rfl,
          coneExtend_cons (φ := (0 : (Fin 3 → E) → ℝ)) hd₂ (fun v h => absurd rfl h)
            (show w 2 ∈ P₂ from ⟨hw2 ▸ hσ, hw2 ▸ hσ2⟩) hl]
        rw [show g₂ (w 2) = edgePrimitive (n ![v 0, v 1, v 2] * ω.toFun v) v from
            (congrArg g₂ hw2).trans (dif_pos ⟨hσ, hσ2⟩),
          edgePrimitive_apply, if_neg, mul_zero]
        · intro h
          refine hwv (funext fun i => ?_)
          fin_cases i
          · exact congrFun hwt 0
          · exact congrFun hwt 1
          · exact congrFun hwt 2
          · exact congrFun h 0
          · exact congrFun h 1
        · intro h
          have h3 := congrArg col (congrFun h 0)
          have hc : ∀ i, col (w i) = i := fun i => congrFun hwc i
          simp [hc, hvc, v] at h3
      · exact fun h => absurd (mem_filter.2 ⟨mem_listings.2 (hp₁ σ hσ hσ2), hp₂ σ hσ hσ2, rfl⟩) h
  have hV₂ : ∀ x, (x ∈ A → col x = 2) ↔ x ∈ V₃ ∪ P₂ := fun x => by
    by_cases h : x ∈ A <;> simp [V₃, P₂, h]
  exact ⟨φ₁, ha₁, fun u hu => ⟨(hs₁ u hu).1, fun i => (hV₂ _).2 ((hs₁ u hu).2 i)⟩,
    fun u hu huV => hc₁ u hu fun i => (hV₂ _).1 (huV i), hv₁, hval⟩

/-- **Dual cocycles.** -/
theorem exists_dualCocycle
    (hedge : ∀ e ∈ A, col e = 1 → ∃ p, ∀ ψ : (Fin 3 → E) → ℝ, IsAlternating ψ →
      (∀ u : Fin 4 → E, IsLinkListing K {x | x ∈ A → col x = 2} e u →
        coboundary E 2 ψ u = 0) →
      ∑ v ∈ listings 4 hK with col ∘ v = id ∧ v 0 = p ∧ v 1 = e,
        (ω.toFun v : ℝ) * ψ ![v 2, v 3, v 4] = 0 →
      ∃ g : (Fin 2 → E) → ℝ, IsAlternating g ∧
        ∀ h, IsLinkListing K {x | x ∈ A → col x = 2} e h → coboundary E 1 g h = ψ h)
    (hvert : ∀ a ∈ A, col a = 0 → ∀ ψ : (Fin 3 → E) → ℝ, IsAlternating ψ →
      (∀ u : Fin 4 → E, IsLinkListing K {x | x ∈ A → 1 ≤ col x} a u →
        coboundary E 2 ψ u = 0) →
      ∃ g : (Fin 2 → E) → ℝ, IsAlternating g ∧
        ∀ h, IsLinkListing K {x | x ∈ A → 1 ≤ col x} a h → coboundary E 1 g h = ψ h) :
    ∃ φ ∈ cocycles K (K.boundary 4) 2, (∀ u, (∀ i, u i ∉ A) → φ u = 0) ∧
      ∀ t ∈ fronts hK col A, dualChain hK ω.toFun col φ t = n t := by
  classical
  obtain ⟨φ₁, ha₁, hs₁, hc₁, hv₁, hval⟩ :=
    exists_triangleStage (ω := ω) hinj hdown hAcol hbdry hpick hrigid hn
  have hsame : ∀ k : Fin 5, ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s,
      x ∈ {x | x ∈ A ∧ col x = k} → y ∈ {x | x ∈ A ∧ col x = k} → x = y :=
    fun k s hs x hx y hy hx' hy' => hinj s hs hx hy (hx'.2.trans hy'.2.symm)
  have hex₁ : ∀ e ∈ {x | x ∈ A ∧ col x = 1}, ∃ g : (Fin 2 → E) → ℝ, IsAlternating g ∧
      ∀ h, IsLinkListing K {x | x ∈ A → col x = 2} e h → coboundary E 1 g h = φ₁ h := by
    rintro e ⟨he, he1⟩
    obtain ⟨p, hp⟩ := hedge e he he1
    refine hp φ₁ ha₁ (fun u hu => hc₁ u (isOrderedFace_comp hu.1 (Fin.succ_injective _)) hu.2) ?_
    have h0 : ∑ t ∈ fronts hK col A with t ∘ (2 : Fin 3).succAbove = ![p, e],
        dualChain hK ω.toFun col φ₁ t = 0 :=
      (sum_congr rfl fun t ht => hval t (mem_filter.1 ht).1).trans (hn 2 ![p, e])
    refine Eq.trans ?_ h0
    simp only [dualChain]
    rw [sum_comm' (s := {t ∈ fronts hK col A | t ∘ (2 : Fin 3).succAbove = ![p, e]})
      (t' := {v ∈ listings 4 hK | col ∘ v = id ∧ ![v 0, v 1, v 2] ∈ fronts hK col A ∧
        v 0 = p ∧ v 1 = e}) (s' := fun v => {![v 0, v 1, v 2]}) fun t v => ?_]
    · simp only [sum_singleton]
      refine (sum_subset_zero_on_sdiff (fun v hv => ?_) (fun v hv => ?_) fun _ _ => rfl).symm
      · simp only [mem_filter] at hv ⊢
        exact ⟨hv.1, hv.2.1, hv.2.2.2⟩
      · simp only [mem_sdiff, mem_filter, not_and] at hv
        by_contra hne
        exact hv.2 hv.1.1 hv.1.2.1 (front_mem_fronts hdown hv₁ (mem_listings.1 hv.1.1) hv.1.2.1
          (right_ne_zero_of_mul hne)) hv.1.2.2.1 hv.1.2.2.2
    · have hj : ∀ v : Fin 5 → E,
          ![v 0, v 1, v 2] ∘ (2 : Fin 3).succAbove = ![p, e] ↔ v 0 = p ∧ v 1 = e := fun v =>
        ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩,
          fun h => funext fun k => by fin_cases k <;> [exact h.1; exact h.2]⟩
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨⟨ht, htg⟩, hv, hvc, rfl⟩; exact ⟨rfl, hv, hvc, ht, (hj v).1 htg⟩
      · rintro ⟨rfl, hv, hvc, ht, htg⟩; exact ⟨⟨ht, (hj v).2 htg⟩, hv, hvc, rfl⟩
  obtain ⟨φ₂, ha₂, hs₂, hc₂, he₂⟩ := exists_coneExtension (P := {x | x ∈ A ∧ col x = 1}) ha₁
    (fun x hx h => by simp [hx h.1] at h) hs₁ (hsame 1) hc₁ hex₁
  have hV₁ : ∀ x, x ∈ {x | x ∈ A → col x = 2} ∪ {x | x ∈ A ∧ col x = 1} ↔
      (x ∈ A → 1 ≤ col x) := fun x => by
    by_cases h : x ∈ A
    · have := hAcol x h
      simp only [Set.mem_union, Set.mem_ofPred_eq, h, true_and, forall_const]
      omega
    · simp [h]
  obtain ⟨φ, ha, hs, hc, he⟩ := exists_coneExtension
    (V := {x | x ∈ A → 1 ≤ col x}) (P := {x | x ∈ A ∧ col x = 0}) ha₂
    (fun x hx h => by simpa [h.2] using hx h.1)
    (fun u hu => ⟨(hs₂ u hu).1, fun i => (hV₁ _).1 ((hs₂ u hu).2 i)⟩) (hsame 0)
    (fun u hu huV => hc₂ u hu fun i => (hV₁ _).2 (huV i))
    (fun a ha => hvert a ha.1 ha.2 φ₂ ha₂ fun u hu =>
      hc₂ u (isOrderedFace_comp hu.1 (Fin.succ_injective _)) fun i => (hV₁ _).2 (hu.2 i))
  have hlow : ∀ u, (∀ i, u i ∈ A → col (u i) = 2) → φ u = φ₁ u := fun u hu => by
    rw [he u fun i => (hV₁ _).1 (Or.inl (hu i)), he₂ u hu]
  have hout : ∀ u, (∀ i, u i ∉ A) → φ u = 0 := fun u hu => by
    rw [hlow u fun i h => absurd h (hu i), hv₁ u hu]
  refine ⟨φ, ⟨⟨ha, fun u hu => by_contra fun h => hu (hs u h).1,
    fun u hu => hout u fun i => hbdry _ hu.2 _ (by simp)⟩,
    fun u hu => hc u hu fun i => ?_⟩, hout, fun t ht => ?_⟩
  · by_cases h : u i ∈ A
    · simp only [Set.mem_union, Set.mem_ofPred_eq, h, true_and, forall_const]
      omega
    · exact Or.inl fun h' => absurd h' h
  · rw [← hval t ht]
    refine sum_congr rfl fun v hv => ?_
    rw [hlow _ fun i hA => ?_]
    have hc' : ∀ i, col (v i) = i := fun i => congrFun (mem_filter.1 hv).2.1 i
    have := hAcol _ hA
    fin_cases i <;> simp [hc'] at this ⊢

end SimplicialCochain
