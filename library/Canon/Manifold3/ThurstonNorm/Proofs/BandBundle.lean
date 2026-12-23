/-
A product band and a product arc make a bundle over the circle.
-/
import Canon.Lemmas.CircleFibration.SurfaceFibre
import Canon.Lemmas.Surface.ChiMinus
import Canon.Lemmas.Topology.CircleClass
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Lemmas.Topology.MappingTorus.Cylinder

/-!
# A product band and a product arc make a bundle

Let `F` be a map of a compact Hausdorff space to the circle.  Cut the circle at two points into an
arc `[a, b]` and the complementary arc `[b, a + 1]`, in turns, and suppose that `F` is a product
over the second arc and that the preimage of the first one is a product from the fibre over `a`
to the fibre over `b`, not necessarily compatibly with `F`.  Then the space is the mapping torus
of a homeomorphism of the fibre over `a` and its projection to the circle is homotopic to `F`.

## Main results

* `Circle.exists_homotopic_locallyTrivial_of_band`
* `Manifold3.fibersOverCircle_of_band`
-/

open Set Topology Bundle MappingTorusB Real
open scoped unitInterval

namespace Circle

variable {N S : Type*} [TopologicalSpace N] [CompactSpace N] [T2Space N] [TopologicalSpace S]

/-- **A product band and a product arc make a bundle.**  A map to the circle that is a product
over the arc `[b, a + 1]`, and whose part over the arc `[a, b]` is a product from the fibre over
`a` to the fibre over `b`, is homotopic to a locally trivial map, all whose fibres are
homeomorphic to the fibre over `a`. -/
theorem exists_homotopic_locallyTrivial_of_band (F : C(N, Circle)) {a b : ℝ} (hab : a < b)
    (hb : b < a + 1) {U : Set Circle} (h : ↥(F ⁻¹' U) ≃ₜ ↥U × S)
    (hh : ∀ x, ((h x).1 : Circle) = F x)
    (hU : MapsTo (fun t : ℝ => Circle.exp (2 * π * t)) (Icc b (a + 1)) U)
    (H : C(↥(F ⁻¹' {Circle.exp (2 * π * a)}) × I, N)) (hinj : Function.Injective H)
    (hrange : range H = F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b))
    (h0 : ∀ x, H (x, 0) = x)
    (h1 : range (fun x => H (x, 1)) = F ⁻¹' {Circle.exp (2 * π * b)}) :
    ∃ F' : C(N, Circle), F'.Homotopic F ∧
      (∀ z, ∃ T : Trivialization (F' ⁻¹' {z}) F', z ∈ T.baseSet) ∧
      ∀ z, Nonempty (↥(F ⁻¹' {Circle.exp (2 * π * a)}) ≃ₜ ↥(F' ⁻¹' {z})) := by
  set B := ↥(F ⁻¹' {Circle.exp (2 * π * a)})
  set e : ℝ → Circle := fun t => Circle.exp (2 * π * t) with he
  have hec : Continuous e := by fun_prop
  have heq : ∀ {t u : ℝ}, e t = e u → ∃ n : ℤ, u = t + n := exp_two_pi_mul_eq_iff.1
  have hea : e (a + 1) = e a := (exp_two_pi_mul_eq_iff.2 ⟨1, by simp⟩).symm
  have hBc : CompactSpace B :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage F.continuous).isCompact
  have hR : ∀ p, F (H p) ∈ e '' Icc a b := fun p => hrange.subset (mem_range_self p)
  have hH1 : ∀ x, F (H (x, 1)) = e b := fun x => h1.subset (mem_range_self x)
  have hbU : e b ∈ U := hU ⟨le_rfl, hb.le⟩
  have hH1U : ∀ x, H (x, 1) ∈ F ⁻¹' U := fun x => show F _ ∈ U from (hH1 x).symm ▸ hbU
  -- the fibre coordinate of the upper end of the band
  let sc : B → S := fun x => (h ⟨H (x, 1), hH1U x⟩).2
  have hsc : Continuous sc :=
    continuous_snd.comp (h.continuous.comp (Continuous.subtype_mk (by fun_prop) _))
  have hscfst : ∀ x, (h ⟨H (x, 1), hH1U x⟩).1 = ⟨e b, hbU⟩ := fun x =>
    Subtype.ext ((hh _).trans (hH1 x))
  have hsym : ∀ w : ↥U × S, F (h.symm w) = w.1 := fun w =>
    (hh (h.symm w)).symm.trans (by rw [h.apply_symm_apply])
  -- the product over the second arc, read from the band
  let P : B → Icc b (a + 1) → N := fun x t => h.symm (⟨e t, hU t.2⟩, sc x)
  have hP : Continuous fun p : B × Icc b (a + 1) => P p.1 p.2 :=
    continuous_subtype_val.comp (h.symm.continuous.comp
      ((Continuous.subtype_mk (by fun_prop) _).prodMk (hsc.comp continuous_fst)))
  have hFP : ∀ x t, F (P x t) = e t := fun x t => hsym _
  have hPb : ∀ x (t : Icc b (a + 1)), (t : ℝ) = b → P x t = H (x, 1) := fun x t ht => by
    have : ((⟨e t, hU t.2⟩, sc x) : ↥U × S) = h ⟨H (x, 1), hH1U x⟩ :=
      Prod.ext (by rw [hscfst]; exact Subtype.ext (congrArg e ht)) rfl
    show ((h.symm _ : ↥(F ⁻¹' U)) : N) = _
    rw [this, h.symm_apply_apply]
  have hPinj : ∀ x y t, P x t = P y t → x = y := fun x y t hxy => by
    have hpair : ((⟨e t, hU t.2⟩, sc x) : ↥U × S) = (⟨e t, hU t.2⟩, sc y) :=
      h.symm.injective (Subtype.ext hxy)
    have hst : sc x = sc y := (congrArg (fun w : ↥U × S => w.2) hpair :)
    have : H (x, 1) = H (y, 1) := congrArg Subtype.val (h.injective
      (Prod.ext ((hscfst x).trans (hscfst y).symm) hst) :
        (⟨H (x, 1), hH1U x⟩ : ↥(F ⁻¹' U)) = ⟨H (y, 1), hH1U y⟩)
    exact congrArg Prod.fst (hinj this)
  have hPsurj : ∀ y : ↥(F ⁻¹' U), ∀ t : Icc b (a + 1), F y = e t → ∃ x, P x t = y :=
      fun y t hy => by
    let w : N := h.symm (⟨e b, hbU⟩, (h y).2)
    have hw : w ∈ range fun x => H (x, 1) := h1.symm ▸ hsym _
    obtain ⟨x, hx⟩ := hw
    refine ⟨x, ?_⟩
    have hscx : sc x = (h y).2 := by
      show (h _).2 = _
      rw [show (⟨H (x, 1), hH1U x⟩ : ↥(F ⁻¹' U)) = h.symm (⟨e b, hbU⟩, (h y).2) from
        Subtype.ext hx, h.apply_symm_apply]
    have : ((⟨e t, hU t.2⟩, sc x) : ↥U × S) = h y :=
      Prod.ext (Subtype.ext (hy.symm.trans (hh y).symm)) hscx
    show ((h.symm _ : ↥(F ⁻¹' U)) : N) = _
    rw [this, h.symm_apply_apply]
  -- the first return
  let top : Icc b (a + 1) := ⟨a + 1, hb.le, le_rfl⟩
  let f : B → B := fun x => ⟨P x top, (hFP x top).trans hea⟩
  have hf : IsHomeomorph f := by
    refine isHomeomorph_iff_continuous_bijective.2 ⟨?_, fun x y hxy => ?_, fun z => ?_⟩
    · exact Continuous.subtype_mk (hP.comp (continuous_id.prodMk continuous_const)) _
    · exact hPinj x y top (congrArg (fun z : B => (z : N)) hxy)
    · have hz : F z = e top := (show F z = e a from z.2).trans hea.symm
      obtain ⟨x, hx⟩ := hPsurj ⟨z, show F z ∈ U from hz.symm ▸ hU top.2⟩ top hz
      exact ⟨x, Subtype.ext hx⟩
  let ψ : B ≃ₜ B := hf.homeomorph.symm
  have hψ : ∀ x, f (ψ x) = x := fun x => hf.homeomorph.apply_symm_apply x
  -- the glued cylinder
  have hv : 0 < b - a := sub_pos.2 hab
  let lo : B × I → N := fun p => H (p.1, projIcc 0 1 zero_le_one ((p.2 : ℝ) / (b - a)))
  let hi : B × I → N := fun p => P p.1 (projIcc b (a + 1) hb.le (a + p.2))
  have hloc : Continuous lo := by fun_prop
  have hhic : Continuous hi := hP.comp (continuous_fst.prodMk (by fun_prop))
  have hjoin : ∀ p : B × I, (p.2 : ℝ) = b - a → lo p = hi p := fun p hp => by
    have e1 : projIcc (0 : ℝ) 1 zero_le_one ((p.2 : ℝ) / (b - a)) = 1 := by
      rw [hp, div_self hv.ne', projIcc_right]
      rfl
    have e2 : ((projIcc b (a + 1) hb.le (a + p.2) : Icc b (a + 1)) : ℝ) = b := by
      rw [hp, add_sub_cancel, projIcc_left]
    show H _ = P _ _
    rw [e1, hPb _ _ e2]
  let G : C(B × I, N) := ⟨fun p => if (p.2 : ℝ) ≤ b - a then lo p else hi p,
    Continuous.if_le hloc hhic (by fun_prop) continuous_const hjoin⟩
  have hGhi : ∀ p : B × I, b - a ≤ (p.2 : ℝ) → G p = hi p := fun p hp => by
    show ite _ _ _ = _
    split_ifs with hle
    · exact hjoin p (le_antisymm hle hp)
    · rfl
  have hGlo : ∀ p : B × I, (p.2 : ℝ) ≤ b - a → G p = lo p := fun p hp => if_pos hp
  have hFhi : ∀ p : B × I, b - a ≤ (p.2 : ℝ) → F (hi p) = e (a + p.2) := fun p hp => by
    show F (P _ _) = _
    rw [hFP, projIcc_of_mem _ ⟨by linarith, by linarith [p.2.2.2]⟩]
  have hG0 : ∀ x, G (x, 0) = x := fun x => by
    rw [hGlo _ (by simpa using hv.le)]
    show H _ = _
    rw [show ((0 : I) : ℝ) / (b - a) = 0 by simp, projIcc_left]
    exact h0 x
  have hG1 : ∀ x, G (x, 1) = f x := fun x => by
    rw [hGhi _ (by simp; linarith)]
    show P _ _ = P _ _
    congr 1
    simp [top]
  have hglue : ∀ x, G (x, 0) = G (ψ x, 1) := fun x => by rw [hG0, hG1, hψ]
  -- a point of the band is in the upper part only on the seam
  have hcross : ∀ p r : B × I, (p.2 : ℝ) ≤ b - a → b - a ≤ (r.2 : ℝ) → G p = G r →
      p = r ∨ p.2 = 0 ∧ r.2 = 1 ∧ r.1 = ψ p.1 := fun p r hp hr hpr => by
    obtain ⟨t, ht, hte⟩ := hR (p.1, projIcc 0 1 zero_le_one ((p.2 : ℝ) / (b - a)))
    have hte' : e t = e (a + r.2) := by
      rw [hte, ← hFhi r hr, ← hGhi r hr, ← hpr, hGlo p hp]
    obtain ⟨n, hn⟩ := heq hte'
    have hn0 : (0 : ℝ) ≤ n := by linarith [ht.2]
    have hn1 : (n : ℝ) ≤ 1 := by linarith [ht.1, r.2.2.2]
    obtain rfl | rfl : n = 0 ∨ n = 1 := by
      have : 0 ≤ n := by exact_mod_cast hn0
      have : n ≤ 1 := by exact_mod_cast hn1
      omega
    · left
      have hrv : (r.2 : ℝ) = b - a := by push_cast at hn; linarith [ht.2]
      have hloeq : lo p = lo r := by rw [← hGlo p hp, hpr, hGlo r hrv.le]
      have := congrArg (fun q : B × I => (q.1, (q.2 : ℝ))) (hinj hloeq)
      rw [Prod.mk.injEq, projIcc_of_mem _ ⟨div_nonneg p.2.2.1 hv.le, (div_le_one hv).2 hp⟩,
        projIcc_of_mem _ ⟨div_nonneg r.2.2.1 hv.le, (div_le_one hv).2 hrv.le⟩] at this
      exact Prod.ext this.1 (Subtype.ext ((div_left_inj' hv.ne').1 this.2))
    · right
      have hr1 : r.2 = 1 := Subtype.ext (show (r.2 : ℝ) = 1 by
        push_cast at hn; linarith [ht.1, r.2.2.2])
      have hz : lo p = H (f r.1, 0) := by
        rw [← hGlo p hp, hpr, h0, ← hG1, show r = (r.1, (1 : I)) from Prod.ext rfl hr1]
      have := congrArg (fun q : B × I => (q.1, (q.2 : ℝ))) (hinj hz)
      rw [Prod.mk.injEq, projIcc_of_mem _ ⟨div_nonneg p.2.2.1 hv.le, (div_le_one hv).2 hp⟩] at this
      refine ⟨Subtype.ext ?_, hr1, ?_⟩
      · simpa [hv.ne'] using this.2
      · rw [this.1]
        exact (hf.homeomorph.symm_apply_apply r.1).symm
  have hG : ∀ p r : B × I, G p = G r ↔ SameOrbit ψ (p.1, (p.2 : ℝ)) (r.1, (r.2 : ℝ)) := by
    intro p r
    rw [sameOrbit_iff_of_mem_Icc ψ p.2.2 r.2.2]
    constructor
    · intro hpr
      rcases le_total (p.2 : ℝ) (b - a) with hp | hp <;>
        rcases le_total (r.2 : ℝ) (b - a) with hr | hr
      · have hloeq : lo p = lo r := by rw [← hGlo p hp, hpr, hGlo r hr]
        have := congrArg (fun q : B × I => (q.1, (q.2 : ℝ))) (hinj hloeq)
        rw [Prod.mk.injEq, projIcc_of_mem _ ⟨div_nonneg p.2.2.1 hv.le, (div_le_one hv).2 hp⟩,
          projIcc_of_mem _ ⟨div_nonneg r.2.2.1 hv.le, (div_le_one hv).2 hr⟩] at this
        exact Or.inl ⟨this.1, (div_left_inj' hv.ne').1 this.2⟩
      · rcases hcross p r hp hr hpr with rfl | ⟨e1, e2, e3⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨by simp [e1], by simp [e2], e3⟩)
      · rcases hcross r p hr hp hpr.symm with rfl | ⟨e1, e2, e3⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨by simp [e2], by simp [e1], e3⟩)
      · have ht : e (a + p.2) = e (a + r.2) := by
          rw [← hFhi p hp, ← hFhi r hr, ← hGhi p hp, hpr, hGhi r hr]
        obtain ⟨n, hn⟩ := heq ht
        have hn0 : n = 0 := by
          have h1' : (n : ℝ) < 1 := by linarith [r.2.2.2]
          have h2' : (-1 : ℝ) < n := by linarith [p.2.2.2]
          have : n < 1 := by exact_mod_cast h1'
          have : -1 < n := by exact_mod_cast h2'
          omega
        have htr : (p.2 : ℝ) = r.2 := by subst hn0; push_cast at hn; linarith
        have hP' : hi p = hi r := by rw [← hGhi p hp, hpr, hGhi r hr]
        refine Or.inl ⟨hPinj p.1 r.1 (projIcc b (a + 1) hb.le (a + p.2)) ?_, htr⟩
        simpa only [hi, htr] using hP'
    · rintro (⟨e1, e2⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩)
      · rw [show p = r from Prod.ext e1 (Subtype.ext e2)]
      · rw [show p = (p.1, (0 : I)) from Prod.ext rfl (Subtype.ext e1),
          show r = (ψ p.1, (1 : I)) from Prod.ext e3 (Subtype.ext e2)]
        exact hglue _
      · rw [show p = (ψ r.1, (1 : I)) from Prod.ext e3 (Subtype.ext e1),
          show r = (r.1, (0 : I)) from Prod.ext rfl (Subtype.ext e2)]
        exact (hglue _).symm
  have hGs : Function.Surjective G := fun y => by
    set t := circleTurn a (F y) with htdef
    have ht : t ∈ Ico a (a + 1) := circleTurn_mem a (F y)
    rcases le_total t b with htb | htb
    · have hy : y ∈ range H := hrange.symm ▸ ⟨t, ⟨ht.1, htb⟩, exp_circleTurn a (F y)⟩
      obtain ⟨⟨x, u⟩, rfl⟩ := hy
      have hu : (u : ℝ) * (b - a) ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg u.2.1 hv.le, mul_le_one₀ u.2.2 hv.le (by linarith)⟩
      refine ⟨(x, ⟨_, hu⟩), ?_⟩
      rw [hGlo _ (mul_le_of_le_one_left hv.le u.2.2)]
      show H _ = _
      rw [mul_div_cancel_right₀ _ hv.ne', projIcc_val]
    · have hFy : F y = e (⟨t, htb, ht.2.le⟩ : Icc b (a + 1)) := (exp_circleTurn a (F y)).symm
      obtain ⟨x, hx⟩ := hPsurj ⟨y, show F y ∈ U from hFy.symm ▸ hU ⟨htb, ht.2.le⟩⟩
        ⟨t, htb, ht.2.le⟩ hFy
      refine ⟨(x, ⟨t - a, by linarith [ht.1], by linarith [ht.2]⟩), ?_⟩
      rw [hGhi _ (sub_le_sub_right htb a)]
      simpa [hi, projIcc_of_mem _ (show t ∈ Icc b (a + 1) from ⟨htb, ht.2.le⟩)] using hx
  obtain ⟨q, hq, hqG⟩ := exists_isPresentation_of_cylinder G hGs hG
  -- the change of height, zero on the seam and over the second arc
  let s₀ : ℝ := (b + (a + 1)) / 2 - 1
  let d₀ : B × I → ℝ := fun p =>
    if (p.2 : ℝ) ≤ b - a then a + p.2 - circleTurn s₀ (F (lo p)) else 0
  have hturn : ∀ {t : ℝ}, t ∈ Icc a b → circleTurn s₀ (e t) = t := fun {t} ht =>
    circleTurn_exp ⟨by simp only [s₀]; linarith [ht.1], by simp only [s₀]; linarith [ht.2]⟩
  have hd0 : ∀ x, d₀ (x, 0) = 0 := fun x => by
    show ite _ _ _ = _
    rw [if_pos (by simpa using hv.le), ← hGlo _ (by simpa using hv.le), hG0,
      show F x = e a from x.2, hturn ⟨le_rfl, hab.le⟩]
    simp
  have hd1 : ∀ x, d₀ (x, 1) = 0 := fun x => if_neg (by simp; linarith)
  have hd₀ : Continuous d₀ := by
    refine Continuous.if_le ?_ continuous_const (by fun_prop) continuous_const fun p hp => ?_
    · refine Continuous.sub (by fun_prop) (continuous_iff_continuousAt.2 fun p => ?_)
      have hne : F (lo p) ≠ e s₀ := fun hcon => by
        obtain ⟨t, ht, hte⟩ := hR (p.1, projIcc 0 1 zero_le_one ((p.2 : ℝ) / (b - a)))
        obtain ⟨n, hn⟩ := heq (hte.trans hcon)
        have h1' : (n : ℝ) < 0 := by simp only [s₀] at hn; linarith [ht.1, ht.2]
        have h2' : (-1 : ℝ) < n := by simp only [s₀] at hn; linarith [ht.1, ht.2]
        have : n < 0 := by exact_mod_cast h1'
        have : -1 < n := by exact_mod_cast h2'
        omega
      exact (continuousAt_circleTurn hne).comp (f := fun p => F (lo p))
        (F.continuous.comp hloc).continuousAt
    · rw [hjoin p hp, hFhi p hp.ge, hp, add_sub_cancel, hturn ⟨hab.le, le_rfl⟩, sub_self]
  have hGq : IsQuotientMap G := G.continuous.isClosedMap.isQuotientMap G.continuous hGs
  let d : N → ℝ := fun y => d₀ (Function.surjInv hGs y)
  have hd : ∀ p, d (G p) = d₀ p := fun p => by
    rcases (sameOrbit_iff_of_mem_Icc ψ (Function.surjInv hGs (G p)).2.2 p.2.2).1
      ((hG _ _).1 (Function.surjInv_eq hGs (G p))) with ⟨e1, e2⟩ | ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩
    · show d₀ _ = _
      rw [show Function.surjInv hGs (G p) = p from Prod.ext e1 (Subtype.ext e2)]
    · show d₀ _ = _
      rw [show Function.surjInv hGs (G p) = (_, (0 : I)) from Prod.ext rfl (Subtype.ext e1),
        show p = (p.1, (1 : I)) from Prod.ext rfl (Subtype.ext e2), hd0, hd1]
    · show d₀ _ = _
      rw [show Function.surjInv hGs (G p) = (_, (1 : I)) from Prod.ext rfl (Subtype.ext e1),
        show p = (p.1, (0 : I)) from Prod.ext rfl (Subtype.ext e2), hd0, hd1]
  have hdc : Continuous d := hGq.continuous_iff.2 (hd₀.congr fun p => (hd p).symm)
  let F' : C(N, Circle) := ⟨fun y => F y * e (d y), by fun_prop⟩
  have hhom : F'.Homotopic F := ⟨{
    toFun := fun p => F p.2 * e ((1 - (p.1 : ℝ)) * d p.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun y => by simp [F']
    map_one_left := fun y => by simp [he] }⟩
  have hheight : ∀ p : B × I, F' (G p) = e (a + p.2) := fun p => by
    show F (G p) * e (d (G p)) = _
    rw [hd]
    show _ * e (ite _ _ _) = _
    split_ifs with hp
    · rw [hGlo p hp]
      conv_lhs => arg 1; rw [← exp_circleTurn s₀ (F (lo p))]
      simp only [he, ← Circle.exp_add]
      congr 1
      ring
    · rw [hGhi p (le_of_lt (not_le.1 hp)), hFhi p (le_of_lt (not_le.1 hp))]
      simp [he]
  have hperiod : ∀ (t : ℝ) (n : ℤ), e (t + n) = e t := fun t n =>
    (exp_two_pi_mul_eq_iff.2 ⟨n, rfl⟩).symm
  have hheight' : ∀ p : B × ℝ, F' (q p) = e (a + p.2) := fun p => by
    obtain ⟨n, hn, -⟩ := existsUnique_shift_mem_Ico ψ 0 p
    rw [← hq.apply_shift n p]
    have := hheight ((shift ψ n p).1, ⟨_, hn.1, by linarith [hn.2]⟩)
    rw [← hqG] at this
    refine this.trans ?_
    show e (a + (shift ψ n p).2) = _
    rw [shift_apply_snd, ← add_assoc, hperiod]
  have hq' := hq.translate (-a)
  have hp' : ∀ p : B × ℝ, F' (q (p.1, p.2 + -a)) = Circle.exp (2 * π * p.2) := fun p => by
    rw [hheight']
    show Circle.exp _ = _
    congr 1
    ring
  have hfib : ∀ z, Nonempty (B ≃ₜ ↥(F' ⁻¹' {z})) := fun z => by
    have hrangez : range (fun x : B => q (x, circleTurn 0 z + -a)) = F' ⁻¹' {z} := by
      rw [← hq'.preimage_singleton_exp hp' (circleTurn 0 z), exp_circleTurn]
    exact ⟨(hq'.isEmbedding_slice (circleTurn 0 z)).toHomeomorph.trans
      (Homeomorph.setCongr hrangez)⟩
  refine ⟨F', hhom, fun z => ?_, hfib⟩
  obtain ⟨T, hT⟩ := hq'.exists_trivialization hp' z
  exact ⟨T.transFiberHomeomorph (hfib z).some, hT⟩

end Circle

namespace Manifold3

/-- **A product band and a product arc make the class fibred.**  If a map inducing a class is a
product over the arc `[b, a + 1]` and its part over `[a, b]` is a product between the fibres over
the ends, and the fibre over `a` is a compact orientable surface, then the class fibers over the
circle. -/
theorem fibersOverCircle_of_band {N S : Type*} [TopologicalSpace N] [CompactSpace N] [T2Space N]
    [TopologicalSpace S] {x₀ : N} {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (F : C(N, Circle))
    (hφ : ∀ γ, Circle.windingNumber (F x₀) (FundamentalGroup.map F x₀ γ) = φ γ)
    {a b : ℝ} (hab : a < b) (hb : b < a + 1) {U : Set Circle} (h : ↥(F ⁻¹' U) ≃ₜ ↥U × S)
    (hh : ∀ x, ((h x).1 : Circle) = F x)
    (hU : MapsTo (fun t : ℝ => Circle.exp (2 * π * t)) (Icc b (a + 1)) U)
    (H : C(↥(F ⁻¹' {Circle.exp (2 * π * a)}) × I, N)) (hinj : Function.Injective H)
    (hrange : range H = F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b))
    (h0 : ∀ x, H (x, 0) = x)
    (h1 : range (fun x => H (x, 1)) = F ⁻¹' {Circle.exp (2 * π * b)}) {c : ℕ}
    (hc : Surface.HasChiMinus ↥(F ⁻¹' {Circle.exp (2 * π * a)}) c) :
    FibersOverCircle φ := by
  obtain ⟨F', hhom, htriv, hfib⟩ :=
    Circle.exists_homotopic_locallyTrivial_of_band F hab hb h hh hU H hinj hrange h0 h1
  exact fibersOverCircle_iff_forall_hasChiMinus.2 ⟨F', htriv,
    fun z => ⟨c, hc.of_homeomorph (hfib z).some⟩,
    fun γ => ((Circle.ofAdd_round_monodromy_exp _ _).trans
      ((Circle.fundamentalGroupEquiv_map_eq_of_homotopic hhom x₀ γ).trans
        (Circle.ofAdd_round_monodromy_exp _ _).symm)).trans (hφ γ)⟩

end Manifold3
