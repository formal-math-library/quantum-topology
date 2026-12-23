/-
Derivations that are simple on a quotient.
-/
import Canon.Lemmas.RingTheory.Derivation.Simple

/-!
# Derivations that are simple on a quotient

A finitely generated algebra with a derivation has a quotient, not zero, on which the derivation is
simple. If the algebra is a localisation of another one, the image of the latter in the quotient is
simple, too, if the derivation extends a simple one.

* `Derivation.IsSimpleModulo`
* `Derivation.exists_isSimpleModulo`
* `Derivation.IsSimpleModulo.comap`
-/

namespace Derivation

variable {k A A₀ : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing A₀]

/-- An ideal is stable under a derivation if the derivatives of its generators lie in it. -/
theorem mem_map_of_forall_mem (δ : Derivation k A A) {F : Type*} [FunLike F A₀ A]
    [RingHomClass F A₀ A] {f : F} {I : Ideal A₀} (h : ∀ a ∈ I, δ (f a) ∈ I.map f) {s : A}
    (hs : s ∈ I.map f) : δ s ∈ I.map f := by
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨a, ha, rfl⟩ := hs
    exact h a ha
  | zero => exact (map_zero δ).symm ▸ zero_mem _
  | add s t _ _ hs ht => exact (map_add δ s t).symm ▸ add_mem hs ht
  | smul r s hs' hs =>
    rw [smul_eq_mul, leibniz]
    exact add_mem (Ideal.mul_mem_left _ _ hs) (Ideal.mul_mem_right _ _ hs')

/-- A derivation is simple modulo a stable ideal if it is simple on the quotient, which is not
zero. -/
structure IsSimpleModulo (δ : Derivation k A A) (J : Ideal A) : Prop where
  ne_top : J ≠ ⊤
  mem : ∀ a ∈ J, δ a ∈ J
  eq_top : ∀ I : Ideal A, (∀ a ∈ I, δ a ∈ I) → J < I → I = ⊤
  exists_sub_mem : ∀ a, δ a ∈ J → ∃ c : k, a - algebraMap k A c ∈ J

/-- **A derivation is simple modulo some ideal.** -/
theorem exists_isSimpleModulo [IsAlgClosed k] [Algebra.FiniteType k A] [Nontrivial A]
    (δ : Derivation k A A) : ∃ J, δ.IsSimpleModulo J := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨J, ⟨h₁, h₂⟩, h⟩ := set_has_maximal_iff_noetherian.2 ‹IsNoetherianRing A›
    {J : Ideal A | (∀ a ∈ J, δ a ∈ J) ∧ J ≠ ⊤} ⟨⊥, by simp⟩
  have h₃ (I : Ideal A) (hI : ∀ a ∈ I, δ a ∈ I) (hJ : J < I) : I = ⊤ :=
    by_contra fun h' => h I ⟨hI, h'⟩ hJ
  refine ⟨J, h₂, h₁, h₃, fun a ha => ?_⟩
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J h₂
  obtain ⟨w, hw⟩ := Unicity.exists_algHom_ker_eq (k := k) m
  set c := a - algebraMap k A (w a)
  have hc : δ c ∈ J := by simpa [c] using ha
  have hI : ∀ b ∈ J ⊔ Ideal.span {c}, δ b ∈ J ⊔ Ideal.span {c} := fun b hb => by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hb
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [map_add, leibniz, smul_eq_mul, smul_eq_mul, mul_comm c]
    refine add_mem (Ideal.mem_sup_left (h₁ x hx)) (add_mem (Ideal.mem_sup_left ?_)
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self c))))
    exact Ideal.mul_mem_left J r hc
  refine ⟨w a, by_contra fun h' => hm.ne_top (top_le_iff.1 ?_)⟩
  rw [← h₃ _ hI (left_lt_sup.2 fun h => h' (h (Ideal.mem_span_singleton_self c)))]
  refine sup_le hJm ((Ideal.span_singleton_le_iff_mem m).2 ?_)
  rw [← hw, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]

variable {δ : Derivation k A A} {J : Ideal A}

/-- A derivation that is simple modulo an ideal is simple on the quotient. -/
theorem IsSimpleModulo.isSimple (h : δ.IsSimpleModulo J) {N : Type*} [CommRing N] [Algebra k N]
    {q : A →ₐ[k] N} (hq : Function.Surjective q) (hJ : RingHom.ker q = J) {D : Derivation k N N}
    (hD : ∀ a, D (q a) = q (δ a)) : D.IsSimple where
  eq_top I hI h₀ := by
    refine (Ideal.comap_eq_top_iff (f := q)).1 (h.eq_top _ (fun a ha => ?_) ⟨?_, fun h' => h₀ ?_⟩)
    · exact Ideal.mem_comap.2 (hD a ▸ hI _ ha)
    · exact hJ ▸ Ideal.comap_mono bot_le
    · refine (Submodule.eq_bot_iff I).2 fun x hx => ?_
      obtain ⟨a, rfl⟩ := hq x
      exact RingHom.mem_ker.1 (hJ ▸ h' hx)
  mem_range x hx := by
    obtain ⟨a, rfl⟩ := hq x
    obtain ⟨c, hc⟩ := h.exists_sub_mem a (hJ ▸ (hD a).symm.trans hx)
    rw [← hJ, RingHom.mem_ker, map_sub, AlgHom.commutes] at hc
    exact ⟨c, (sub_eq_zero.1 hc).symm⟩

/-- **A derivation that is simple modulo an ideal of a localisation** is simple modulo the ideal of
the elements that lie in it, if it extends a derivation of a domain without stable ideals. -/
theorem IsSimpleModulo.comap (h : δ.IsSimpleModulo J) {B : Type*} [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra k A₀] [Algebra B A₀] [Algebra A₀ A] [IsScalarTower k A₀ A]
    {d : Derivation k B B} (hd : ∀ I : Ideal B, (∀ b ∈ I, d b ∈ I) → I ≠ ⊥ → I = ⊤)
    {δ₀ : Derivation k A₀ A₀} (h₀ : ∀ b, δ₀ (algebraMap B A₀ b) = algebraMap B A₀ (d b)) {e : A}
    (he : IsUnit e)
    (hδ : ∀ a, δ (algebraMap A₀ A a) = e * algebraMap A₀ A (δ₀ a)) {t : B} (ht : t ≠ 0)
    [IsLocalization.Away (algebraMap B A₀ t) A] :
    δ₀.IsSimpleModulo (J.comap (algebraMap A₀ A)) where
  ne_top := Ideal.comap_ne_top _ h.ne_top
  mem a ha := (Ideal.unit_mul_mem_iff_mem J he).1 (hδ a ▸ h.mem _ ha)
  eq_top I hI hJ := by
    let M := Submonoid.powers (algebraMap B A₀ t)
    have hK (a) (ha : a ∈ I) : δ (algebraMap A₀ A a) ∈ I.map (algebraMap A₀ A) :=
      hδ a ▸ Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hI a ha))
    have hT : I.map (algebraMap A₀ A) = ⊤ := h.eq_top _ (fun s => δ.mem_map_of_forall_mem hK) <| by
      refine ⟨IsLocalization.map_under M A J ▸ Ideal.map_mono hJ.le, fun h' => hJ.2 fun a ha => ?_⟩
      exact h' (Ideal.mem_map_of_mem _ ha)
    have h1 : (1 : A) ∈ I.map (algebraMap A₀ A) := hT ▸ Submodule.mem_top
    obtain ⟨⟨a, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff M A).1 h1
    obtain ⟨r, hr⟩ := IsLocalization.exists_of_eq (M := M) ((one_mul _).symm.trans hs)
    obtain ⟨n, hn⟩ := (r * s).2
    have hI' : t ^ n ∈ I.comap (algebraMap B A₀) := by
      have : algebraMap B A₀ t ^ n = r * a := hn.trans hr
      rw [Ideal.mem_comap, map_pow, this]
      exact I.mul_mem_left _ a.2
    refine (Ideal.comap_eq_top_iff (f := algebraMap B A₀)).1 (hd _ (fun b hb => ?_) ?_)
    · exact Ideal.mem_comap.2 (h₀ b ▸ hI _ hb)
    · exact fun h' => pow_ne_zero n ht ((Submodule.mem_bot B).1 (h' ▸ hI'))
  exists_sub_mem a ha := by
    obtain ⟨c, hc⟩ := h.exists_sub_mem (algebraMap A₀ A a) (hδ a ▸ J.mul_mem_left e ha)
    exact ⟨c, by rwa [Ideal.mem_comap, map_sub, ← IsScalarTower.algebraMap_apply]⟩

end Derivation
