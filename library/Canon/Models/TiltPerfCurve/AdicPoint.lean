/-
Continuous points of an adic spectrum in characteristic `p` and their untilts.
-/
import Canon.AlgebraicGeometry.FarguesFontaine.Basic
import Canon.Lemmas.ComplementaryLemmas.Untilt.WittMap
import Canon.Lemmas.ComplementaryLemmas.Untilt.WittQuotient
import Canon.Models.TiltPerfCurve.ResidueRing

/-!
# The untilt of a continuous point

Let `x` be a valuation of a ring `B` of characteristic `p`, bounded by `1` and continuous for the
`I`-adic topology, and let `T` be an element of `I`. The Witt vectors of the perfect valuation ring
of `x` have a valuation at which `p` and the Teichmüller element of `T` are equal.
-/

namespace Canon.Models.TiltPerfCurve

section Adic

variable {A : Type*} [CommRing A] {I : Ideal A} {v : ValuativeRel A}

/-- A valuation continuous for the `I`-adic topology is small on the high powers of `I`. -/
theorem exists_pow_not_vle (hv : @ValuativeRel.IsContinuous A _ I.adicTopology v) {b : A}
    (hb : ¬v.vle b 0) : ∃ n : ℕ, ∀ a ∈ I ^ n, ¬v.vle b a := by
  let _ := I.adicTopology
  obtain ⟨n, -, hn⟩ := I.hasBasis_nhds_zero_adic.mem_iff.1
    ((hv b).mem_nhds (show (0 : A) ∈ {a | ¬v.vle b a} from hb))
  exact ⟨n, fun a ha => hn ha⟩

/-- A valuation that is small on the high powers of `I` is continuous for the `I`-adic topology. -/
theorem isContinuous_of_exists_pow (hv : ∀ b, ¬v.vle b 0 → ∃ n : ℕ, ∀ a ∈ I ^ n, ¬v.vle b a) :
    @ValuativeRel.IsContinuous A _ I.adicTopology v := by
  let _ := I.adicTopology
  intro b
  rw [isOpen_iff_mem_nhds]
  intro a ha
  obtain ⟨n, hn⟩ := hv b fun h => ha (v.vle_trans h (@ValuativeRel.zero_vle A _ v a))
  refine (Ideal.hasBasis_nhds_adic I a).mem_iff.2 ⟨n, trivial, ?_⟩
  rintro _ ⟨c, hc, rfl⟩ h
  rcases v.vle_total a c with h1 | h1
  · exact hn c hc (v.vle_trans h (v.vle_add h1 ((v.vle_total c c).elim id id)))
  · exact ha (v.vle_trans h (v.vle_add ((v.vle_total a a).elim id id) h1))

/-- If all elements of an ideal have value at most that of `m`, then those of its `n`-th power have
value at most that of `m ^ n`. -/
theorem vle_pow_of_mem_pow (h1 : ∀ a, v.vle a 1) {m : A} (hm : ∀ a ∈ I, v.vle a m) (n : ℕ) :
    ∀ a ∈ I ^ n, v.vle a (m ^ n) := by
  induction n with
  | zero => exact fun a _ => (pow_zero m).symm ▸ h1 a
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun b hb c hc => ?_) fun b c hb hc => v.vle_add hb hc
    rw [pow_succ]
    have h2 := v.mul_vle_mul_left (ih b hb) c
    have h3 := v.mul_vle_mul_left (hm c hc) (m ^ n)
    rw [mul_comm c, mul_comm m] at h3
    exact v.vle_trans h2 h3

/-- A valuation bounded by `1` is continuous for the `(g, h)`-adic topology if the powers of `g` and
`h` become small. -/
theorem isContinuous_span_pair {g h : A} (h1 : ∀ a, v.vle a 1)
    (hv : ∀ b, ¬v.vle b 0 → ∃ n : ℕ, ¬v.vle b (g ^ n) ∧ ¬v.vle b (h ^ n)) :
    @ValuativeRel.IsContinuous A _ (Ideal.span {g, h}).adicTopology v := by
  obtain ⟨m, hm, hgm, hhm⟩ : ∃ m, (m = g ∨ m = h) ∧ v.vle g m ∧ v.vle h m :=
    (v.vle_total g h).elim (fun h2 => ⟨h, .inr rfl, h2, (v.vle_total h h).elim id id⟩)
      fun h2 => ⟨g, .inl rfl, (v.vle_total g g).elim id id, h2⟩
  have hm' : ∀ a ∈ Ideal.span {g, h}, v.vle a m := fun a ha => by
    obtain ⟨r, q, rfl⟩ := Ideal.mem_span_pair.1 ha
    have key : ∀ {r g : A}, v.vle g m → v.vle (r * g) m := fun {r g} hg => by
      have h2 := v.mul_vle_mul_left (h1 r) g
      rw [one_mul] at h2
      exact v.vle_trans h2 hg
    exact v.vle_add (key hgm) (key hhm)
  refine isContinuous_of_exists_pow fun b hb => ?_
  obtain ⟨n, hn⟩ := hv b hb
  refine ⟨n, fun a ha hba => ?_⟩
  have h2 := v.vle_trans hba (vle_pow_of_mem_pow h1 hm' n a ha)
  rcases hm with rfl | rfl
  · exact hn.1 h2
  · exact hn.2 h2

end Adic

variable {B : Type*} [CommRing B] (p : ℕ) [Fact p.Prime] [CharP B p] {x : ValuativeRel B}
  (hx : ∀ b, x.vle b 1) {I : Ideal B} (hI : @ValuativeRel.IsContinuous B _ I.adicTopology x) {T : B}
  (hT : T ∈ I)
include hI hT

/-- An element of the ideal of definition is not a unit in the valuation ring of a point. -/
theorem not_isUnit_toPointRing : ¬IsUnit (toPointRing p hx T) := fun h => by
  obtain ⟨n, hn⟩ := exists_pow_not_vle hI x.not_vle_one_zero
  refine hn (T ^ n) (Ideal.pow_mem_pow hT n) ((toPointRing_dvd_iff p hx).1 ?_)
  rw [map_pow]
  exact (h.pow n).dvd

/-- The valuation ring of a point is separated for the powers of an element of the ideal of
definition. -/
theorem eq_zero_of_forall_pow_dvd (c : pointRing p x) (hc : ∀ n : ℕ, toPointRing p hx T ^ n ∣ c) :
    c = 0 := by
  by_contra h0
  obtain ⟨a, ha, hca⟩ := exists_dvd_toPointRing p hx h0
  obtain ⟨n, hn⟩ := exists_pow_not_vle hI ha
  refine hn (T ^ n) (Ideal.pow_mem_pow hT n) ((toPointRing_dvd_iff p hx).1 ?_)
  rw [map_pow]
  exact (hc n).trans hca

/-- The valuation of the Witt vectors of the valuation ring of a point at which `p` and the
Teichmüller element of `T` are equal. -/
@[instance_reducible]
noncomputable def untiltRel : ValuativeRel (WittVector p (pointRing p x)) :=
  ComplementaryLemmas.Untilt.valuativeRel (not_isUnit_toPointRing p hx hI hT)
    (eq_zero_of_forall_pow_dvd p hx hI hT)

/-- At the valuation of the Witt vectors, `p` has the value of `T`, and the Teichmüller element of
an element of `B` has the value of this element. -/
theorem untiltRel_vle_iff (a b : B) (i j : ℕ) :
    (untiltRel p hx hI hT).vle (p ^ i * WittVector.teichmuller p (toPointRing p hx a))
      (p ^ j * WittVector.teichmuller p (toPointRing p hx b)) ↔ x.vle (T ^ i * a) (T ^ j * b) := by
  refine (ComplementaryLemmas.Untilt.vle_congr _ _
    (ComplementaryLemmas.Untilt.xi_dvd_p_pow_mul_sub (toPointRing p hx T) (toPointRing p hx a) i)
    (ComplementaryLemmas.Untilt.xi_dvd_p_pow_mul_sub (toPointRing p hx T) (toPointRing p hx b) j)).trans
    ((ComplementaryLemmas.Untilt.vle_teichmuller_iff _ _).trans ?_)
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
  exact toPointRing_dvd_iff p hx

/-- The value of the Teichmüller element of an element of `B` is zero when that of this element
is. -/
theorem untiltRel_vle_zero_iff (a : B) :
    (untiltRel p hx hI hT).vle (WittVector.teichmuller p (toPointRing p hx a)) 0 ↔ x.vle a 0 := by
  have h := untiltRel_vle_iff p hx hI hT a 0 0 0
  rwa [map_zero, WittVector.teichmuller_zero, mul_zero, mul_zero, pow_zero, pow_zero, one_mul,
    one_mul] at h

/-- The value of `p` is zero when that of `T` is. -/
theorem untiltRel_natCast_vle_zero_iff : (untiltRel p hx hI hT).vle p 0 ↔ x.vle T 0 := by
  refine Iff.trans (ComplementaryLemmas.Untilt.vle_congr _ _ ?_ ?_) (untiltRel_vle_zero_iff p hx hI hT T)
  · exact dvd_refl (ComplementaryLemmas.Untilt.xi p (toPointRing p hx T))
  · rw [sub_self]
    exact dvd_zero _

/-- The powers of the Teichmüller element of an element of the ideal of definition become small. -/
theorem exists_not_vle_teichmuller_pow {b : WittVector p (pointRing p x)}
    (hb : ¬(untiltRel p hx hI hT).vle b 0) : ∃ n : ℕ, ∀ S ∈ I,
      ¬(untiltRel p hx hI hT).vle b (WittVector.teichmuller p (toPointRing p hx S) ^ n) := by
  obtain ⟨c, _, ⟨u, rfl⟩, q, hq⟩ :=
    ComplementaryLemmas.Untilt.exists_teichmuller_mul_unit (toPointRing p hx T) b
  have hc : c ≠ 0 := fun hc => hb ⟨0, q, by
    rwa [hc, WittVector.teichmuller_zero, zero_mul, sub_zero, ← sub_zero b, ← zero_mul 0] at hq⟩
  obtain ⟨a, ha, hca⟩ := exists_dvd_toPointRing p hx hc
  obtain ⟨n, hn⟩ := exists_pow_not_vle hI ha
  refine ⟨n, fun S hS ⟨h, r, hr⟩ => hn (S ^ n) (Ideal.pow_mem_pow hS n)
    ((toPointRing_dvd_iff p hx).1 (dvd_trans ?_ hca))⟩
  refine ComplementaryLemmas.Untilt.dvd_of_dvd_sub (not_isUnit_toPointRing p hx hI hT)
    (eq_zero_of_forall_pow_dvd p hx hI hT) (g := h * ↑u⁻¹) ⟨(r - q) * ↑u⁻¹, ?_⟩
  rw [map_pow, map_pow]
  linear_combination (hr - hq) * ↑u⁻¹ - WittVector.teichmuller p c * u.mul_inv

/-- A valuation restricted from that of the Witt vectors is continuous for the ideal generated by
two elements that go to `p` and to the Teichmüller element of an element of the ideal of definition.
-/
theorem isContinuous_comap_untiltRel {A : Type*} [CommRing A]
    (f : A →+* WittVector p (pointRing p x)) {g h : A} {S : B} (hS : S ∈ I) (hg : f g = p)
    (hh : f h = WittVector.teichmuller p (toPointRing p hx S)) :
    @ValuativeRel.IsContinuous A _ (Ideal.span {g, h}).adicTopology
      ((untiltRel p hx hI hT).comap f) := by
  refine isContinuous_span_pair (fun a => ⟨f a, ?_⟩) fun b hb => ?_
  · rw [map_one, one_mul, sub_self]
    exact dvd_zero _
  · change ¬(untiltRel p hx hI hT).vle (f b) (f 0) at hb
    rw [map_zero] at hb
    obtain ⟨n, hn⟩ := exists_not_vle_teichmuller_pow p hx hI hT hb
    refine ⟨n, fun h1 => hn T hT ?_, fun h1 => hn S hS ?_⟩
    · change (untiltRel p hx hI hT).vle (f b) (f (g ^ n)) at h1
      rw [map_pow, hg] at h1
      refine (ComplementaryLemmas.Untilt.vle_congr _ _ (sub_self (f b) ▸ dvd_zero _) ?_).1 h1
      exact sub_dvd_pow_sub_pow _ _ n
    · change (untiltRel p hx hI hT).vle (f b) (f (h ^ n)) at h1
      rwa [map_pow, hh] at h1

/-- The valuation of the Witt vectors restricts to a valuation of the Witt vectors of the perfect
closure of `B` at which `p` and the Teichmüller element of `T` are equal and the Teichmüller
elements have the values of the point. -/
theorem exists_comap_wittMap_eq :
    ∃ z : ValuativeRel (WittVector p (PerfectClosure B p)),
      z.vle (ComplementaryLemmas.Untilt.xi p (PerfectClosure.of B p T)) 0 ∧
      (∀ a b, z.vle (WittVector.teichmuller p (PerfectClosure.of B p a))
        (WittVector.teichmuller p (PerfectClosure.of B p b)) ↔ x.vle a b) ∧
      ∀ (k₀ : Type) [Field k₀] {R : Type} [CommRing R] [Algebra k₀ R] (f : R →+* B),
        (untiltRel p hx hI hT).comap
            (ComplementaryLemmas.Untilt.wittMap k₀ ((toPointRing p hx).comp f)) =
          z.comap (ComplementaryLemmas.Untilt.wittMap k₀ ((PerfectClosure.of B p).comp f)) := by
  let L := PerfectClosure.lift B p _ (toPointRing p hx)
  have hL : L.comp (PerfectClosure.of B p) = toPointRing p hx :=
    (PerfectClosure.lift B p _).symm_apply_apply _
  refine ⟨(untiltRel p hx hI hT).comap (WittVector.map L), ?_, fun a b => ?_,
    fun k₀ _ R _ _ f => ?_⟩
  · change (untiltRel p hx hI hT).vle (WittVector.map L _) (WittVector.map L 0)
    rw [map_zero, ComplementaryLemmas.Untilt.xi, map_sub, map_natCast, WittVector.map_teichmuller]
    have h := DFunLike.congr_fun hL T
    rw [RingHom.comp_apply] at h
    rw [h]
    exact ⟨0, by rw [zero_mul, sub_zero]; exact dvd_rfl⟩
  · change (untiltRel p hx hI hT).vle (WittVector.map L _) (WittVector.map L _) ↔ _
    have ha := DFunLike.congr_fun hL a
    have hb := DFunLike.congr_fun hL b
    rw [RingHom.comp_apply] at ha hb
    rw [WittVector.map_teichmuller, WittVector.map_teichmuller, ha, hb]
    exact (ComplementaryLemmas.Untilt.vle_teichmuller_iff _ _).trans (toPointRing_dvd_iff p hx)
  · ext F G
    change _ ↔ (untiltRel p hx hI hT).vle (WittVector.map L _) (WittVector.map L _)
    rw [ComplementaryLemmas.Untilt.map_wittMap, ComplementaryLemmas.Untilt.map_wittMap, ← RingHom.comp_assoc, hL]
    exact Iff.rfl

end Canon.Models.TiltPerfCurve
