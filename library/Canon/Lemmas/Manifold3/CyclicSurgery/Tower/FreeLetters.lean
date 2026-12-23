/-
Free letters over a group with sections along their images.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.BandGroup
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Boundary
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Induction

/-!
# Free letters over sections

A subgroup maps to a group `G`, and its image meets a normal subgroup `N` in the image of `K`.
A homomorphism to `G` of the free product of the quotient by `K` with free letters is the given
map modulo `K` and sends the letters into `N`.  It is injective when `G` has sections over the
quotient by `N` along marked elements which are conjugates of the letters or their inverses, and
there are no more letters than marked elements.

## Main results

* `Manifold3.CyclicSurgery.Tower.HasSections.of_conj`, `HasSections.injective_marks`: sections
  move to the letters, and distinct marks are distinct letters.
* `Manifold3.CyclicSurgery.Tower.HasSections.injective_freeLetters`: the injectivity.
* `Manifold3.CyclicSurgery.Tower.HasSections.injective_freeGroup`: the same for letters alone,
  one of them of infinite order in the quotient and the others marked.
-/

namespace Manifold3.CyclicSurgery.Tower

/-- Sections along marked elements that die in the base are sections along elements conjugate to
these or their inverses. -/
theorem HasSections.of_conj {G P : Type} [Group G] [Group P] {J : Type*} {p : G →* P}
    {y z : J → G} (hsec : HasSections p y) (hy1 : ∀ j, p (y j) = 1)
    (hy : ∀ j, ∃ c, y j = c * z j * c⁻¹ ∨ y j = c * (z j)⁻¹ * c⁻¹) : HasSections p z := by
  choose c hc using hy
  have hpow : ∀ j, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ z j = (c j)⁻¹ * y j ^ ε * (c j)⁻¹⁻¹ := fun j =>
    (hc j).elim (fun e => ⟨1, .inl rfl, by simp only [zpow_one, e]; group⟩)
      fun e => ⟨-1, .inr rfl, by simp only [zpow_neg_one, e]; group⟩
  choose ε hε hε' using hpow
  exact hsec.congr (fun j => (c j)⁻¹) ε hε hε' hy1

/-- Sections along the values of letters mark different letters. -/
theorem HasSections.injective_marks {G P : Type} [Group G] [Group P] {J U : Type*} {p : G →* P}
    {z : U → G} {σ : J → U} (hsec : HasSections p fun j => z (σ j))
    (hz : ∀ j, p (z (σ j)) = 1) : Function.Injective σ := fun j j' hjj => by
  classical
  by_contra hne
  obtain ⟨d, -, hd⟩ := hsec.exists_cocycle (V := ℤ) hz (fun k _ => if k = j then 1 else 0)
  have h1 := congrFun (hd j) 1
  have h2 := congrFun (hd j') 1
  rw [hjj, h2] at h1
  simp [Ne.symm hne] at h1

/-- **Free letters over sections.**  With `κ` injective from the quotient by `K` to that by `N`,
letters that die in the latter and are marked in its sections are free over the former. -/
theorem HasSections.injective_freeLetters {P G U : Type} [Group P] [Group G] [Finite U]
    {J : Type*} [Finite J] {κ : P →* G} {K : Subgroup P} [K.Normal] {N : Subgroup G} [N.Normal]
    (hK : N.comap κ = K) {h : Monoid.Coprod (P ⧸ K) (FreeGroup U) →* G}
    (hdef : ∀ g, ∃ k ∈ K, h (.inl (QuotientGroup.mk g)) = κ (g * k))
    (hlet : ∀ u, h (.inr (.of u)) ∈ N) {y : J → G} (hsec : HasSections (QuotientGroup.mk' N) y)
    (σ : J → U)
    (hy : ∀ j, ∃ c, y j = c * h (.inr (.of (σ j))) * c⁻¹ ∨
      y j = c * (h (.inr (.of (σ j))))⁻¹ * c⁻¹)
    (hcard : Nat.card U ≤ Nat.card J) : Function.Injective h := by
  set p := QuotientGroup.mk' N
  set z : U → G := fun u => h (.inr (.of u))
  have hz : ∀ u, p (z u) = 1 := fun u => (QuotientGroup.eq_one_iff _).2 (hlet u)
  have hKN : K ≤ N.comap κ := hK.ge
  -- the composite with forgetting `N` forgets the letters
  let β := QuotientGroup.map K N κ hKN
  have hβ : Function.Injective β := (injective_iff_map_eq_one β).2 fun c hc => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    exact (QuotientGroup.eq_one_iff g).2 (hK.le ((QuotientGroup.eq_one_iff (N := N) _).1 hc))
  have hph : p.comp h = β.comp (Monoid.Coprod.lift (MonoidHom.id _) 1) := by
    refine Monoid.Coprod.hom_ext (MonoidHom.ext fun c => ?_) (FreeGroup.ext_hom _ _ fun u => ?_)
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
      obtain ⟨k, hk, hgk⟩ := hdef g
      simp only [MonoidHom.comp_apply, Monoid.Coprod.lift_apply_inl, MonoidHom.id_apply, hgk,
        map_mul]
      rw [show p (κ k) = 1 from (QuotientGroup.eq_one_iff _).2 (hKN hk), mul_one]
      rfl
    · simpa using hz u
  -- the letters are marked
  have hy1 : ∀ j, p (y j) = 1 := fun j => by
    obtain ⟨c, e | e⟩ := hy j <;> simp [e, hz, z]
  have hsec' : HasSections p fun j => z (σ j) := hsec.of_conj hy1 hy
  have hσi : Function.Injective σ := hsec'.injective_marks fun j => hz _
  have hσ : Function.Bijective σ := hσi.bijective_of_nat_card_le hcard
  -- free kernel and marked letters
  let e : U → Monoid.Coprod (P ⧸ K) (FreeGroup U) := fun u => .inr (.of u)
  have hker : (p.comp h).ker = (Monoid.Coprod.lift (MonoidHom.id _) 1).ker := by
    rw [hph, MonoidHom.ker_comp_of_injective _ β hβ]
  have : IsFreeGroup (p.comp h).ker := hker ▸ Monoid.Coprod.isFreeGroup_ker_lift_id_one _ U
  refine HasSections.injective_comp e ?_ (hker.le.trans (Monoid.Coprod.ker_lift_id_one_le _ U))
    fun u => hz u
  have := hsec'.restrict (Equiv.ofBijective σ hσ).symm (Equiv.injective _)
  convert this using 1
  funext u
  exact congrArg z ((Equiv.ofBijective σ hσ).apply_symm_apply u).symm

/-- **Letters alone over sections.**  A free group is injective in a group with sections along
all of its letters but one, if this one stays of infinite order in the quotient. -/
theorem HasSections.injective_freeGroup {G U : Type} [Group G] [Finite U] {J : Type*} [Finite J]
    {N : Subgroup G} [N.Normal] {h : FreeGroup U →* G} {y : J → G}
    (hsec : HasSections (QuotientGroup.mk' N) y) (hyN : ∀ j, y j ∈ N) (σ : J → U)
    (hy : ∀ j, ∃ c, y j = c * h (.of (σ j)) * c⁻¹ ∨ y j = c * (h (.of (σ j)))⁻¹ * c⁻¹)
    (u₀ : U) (hord : ¬ IsOfFinOrder (QuotientGroup.mk' N (h (.of u₀))))
    (hcard : Nat.card U ≤ Nat.card J + 1) : Function.Injective h := by
  classical
  set p := QuotientGroup.mk' N
  set z : U → G := fun u => h (.of u)
  have hy1 : ∀ j, p (y j) = 1 := fun j => (QuotientGroup.eq_one_iff _).2 (hyN j)
  have hz : ∀ j, p (z (σ j)) = 1 := fun j => by
    obtain ⟨c, e | e⟩ := hy j <;> simpa [e, z] using hy1 j
  have hsec' : HasSections p fun j => z (σ j) := hsec.of_conj hy1 hy
  -- the marks are the letters other than `u₀`
  have hne : ∀ j, σ j ≠ u₀ := fun j e => hord (by
    have := hz j
    rw [e] at this
    simp [z, this])
  let τ : J → {u // u ≠ u₀} := fun j => ⟨σ j, hne j⟩
  have hτ : Function.Bijective τ := by
    refine Function.Injective.bijective_of_nat_card_le
      (fun _ _ e => hsec'.injective_marks hz (congrArg Subtype.val e)) ?_
    have : Fintype U := Fintype.ofFinite U
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_unique (α := {x // x = u₀})]
    omega
  -- the kernel is that of forgetting the marks
  set q := p (z u₀)
  let χ : FreeGroup U →* Multiplicative ℤ := FreeGroup.lift fun u =>
    if u = u₀ then .ofAdd 1 else 1
  let e : {u // u ≠ u₀} → FreeGroup U := fun u => .of u.1
  have he : ∀ u, p (h (e u)) = 1 := fun u => by
    obtain ⟨j, rfl⟩ := hτ.2 u
    exact hz j
  have hph : p.comp h = (zpowersHom _ q).comp χ := FreeGroup.ext_hom _ _ fun u => by
    by_cases hu : u = u₀
    · simp [χ, hu, q, z]
    · simp [χ, hu, he ⟨u, hu⟩, e]
  have hker : (p.comp h).ker ≤ Subgroup.normalClosure (Set.range e) := fun x hx => by
    set N' := Subgroup.normalClosure (Set.range e)
    have hπ : QuotientGroup.mk' N' = (zpowersHom _ (QuotientGroup.mk' N' (.of u₀))).comp χ :=
      FreeGroup.ext_hom _ _ fun u => by
        by_cases hu : u = u₀
        · simp [χ, hu]
        · simpa [χ, hu] using (QuotientGroup.eq_one_iff _).2
            (Subgroup.subset_normalClosure (s := Set.range e) ⟨⟨u, hu⟩, rfl⟩)
    rw [MonoidHom.mem_ker, hph, MonoidHom.comp_apply, zpowersHom_apply] at hx
    have hn : (χ x).toAdd = 0 := by
      by_contra hn
      exact hord (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, hn, hx⟩)
    refine (QuotientGroup.eq_one_iff x).1 ?_
    have := DFunLike.congr_fun hπ x
    simpa [hn] using this
  refine HasSections.injective_comp e ?_ hker he
  have := hsec'.restrict (Equiv.ofBijective τ hτ).symm (Equiv.injective _)
  convert this using 1
  funext u
  exact congrArg (fun v : {v // v ≠ u₀} => z v.1)
    ((Equiv.ofBijective τ hτ).apply_symm_apply u).symm

end Manifold3.CyclicSurgery.Tower
