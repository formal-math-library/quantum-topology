/-
Sections of extensions by functions along a chain of fillings.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Twist
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Sections of extensions by functions along a chain of fillings

A group over `P` with marked elements has sections if each of its extensions by the functions from
`P` to a rational space, moved through `P`, has a section with arbitrary values on the marked
elements.  A subgroup of `P` has sections for no marked elements, and sections pass from the
quotient by an element to the group if that element is aspherical: in every extension by a kernel
that centralises a lift of it, the normal closure of the lift meets the kernel trivially.  So they
exist along a chain of fillings, and give the lifts and the cocycles of the tower.

## Main definitions

* `Manifold3.CyclicSurgery.Tower.HasSections`
* `Manifold3.CyclicSurgery.Tower.IsAsphericalRelator`

## Main results

* `Manifold3.CyclicSurgery.Tower.hasSections_of_injective`, `HasSections.of_quotient`.
* `Manifold3.CyclicSurgery.Tower.HasSections.exists_lift`, `HasSections.exists_cocycle`.

This file contains lemmas and auxiliary definitions only.
-/

namespace Manifold3.CyclicSurgery.Tower

universe u

variable {G G' P : Type u} [Group G] [Group G'] [Group P] {J : Type*}

/-- Every extension by functions on `P` has a section with given values on the marked elements. -/
def HasSections (p : G →* P) (e : J → G) : Prop :=
  ∀ (E V : Type u) [Group E] [AddCommGroup V] (π : E →* G)
    (ι : Multiplicative (P → V) →* E), Function.Surjective π → Function.Injective ι →
    π.ker = ι.range →
    (∀ x f, x * ι (.ofAdd f) * x⁻¹ = ι (.ofAdd fun t => f ((p (π x))⁻¹ * t))) →
    ∀ r : J → E, (∀ j, π (r j) = e j) → ∃ s : G →* E, π.comp s = MonoidHom.id G ∧ ∀ j, s (e j) = r j

/-- In every extension, the normal closure of a lift centralised by the kernel meets the kernel
trivially. -/
def IsAsphericalRelator (w : G) : Prop :=
  ∀ (E : Type u) [Group E] (π : E →* G), Function.Surjective π → ∀ r : E, π r = w →
    (∀ k ∈ π.ker, Commute k r) → Subgroup.normalClosure {r} ⊓ π.ker = ⊥

/-- A subgroup that meets each fibre once gives a section. -/
theorem exists_section_of_subgroup {E : Type*} [Group E] (π : E →* G) (S : Subgroup E)
    (hinj : ∀ x ∈ S, π x = 1 → x = 1) (hsurj : ∀ g, ∃ x ∈ S, π x = g) :
    ∃ s : G →* E, π.comp s = MonoidHom.id G ∧ ∀ x ∈ S, s (π x) = x := by
  let e := MulEquiv.ofBijective (π.comp S.subtype)
    ⟨(injective_iff_map_eq_one _).2 fun x hx => Subtype.ext (hinj x.1 x.2 hx),
      fun g => by obtain ⟨x, hx, rfl⟩ := hsurj g; exact ⟨⟨x, hx⟩, rfl⟩⟩
  refine ⟨S.subtype.comp e.symm.toMonoidHom, MonoidHom.ext fun g => e.apply_symm_apply g,
    fun x hx => ?_⟩
  show ((e.symm (π x) : S) : E) = x
  rw [show π x = e ⟨x, hx⟩ from rfl, e.symm_apply_apply]

/-- A subgroup of `P` has sections. -/
theorem hasSections_of_injective [IsEmpty J] {p : G →* P} (hp : Function.Injective p)
    (e : J → G) : HasSections p e := by
  intro E V _ _ π ι hπ hι hker hconj r _
  obtain ⟨σ, hσ⟩ := hπ.hasRightInverse
  let rep : P → P := fun t => (Quotient.mk (QuotientGroup.rightRel p.range) t).out
  have hrep : ∀ t, ∃ g, p g * rep t = t := fun t => by
    obtain ⟨g, hg⟩ := QuotientGroup.rightRel_apply.1 (Quotient.exact (Quotient.out_eq _) :
      (QuotientGroup.rightRel p.range) (rep t) t)
    exact ⟨g, by rw [hg, inv_mul_cancel_right]⟩
  choose rt hrt using hrep
  have hshift : ∀ g t, rt ((p g)⁻¹ * t) = g⁻¹ * rt t ∧ rep ((p g)⁻¹ * t) = rep t := fun g t => by
    have h : rep ((p g)⁻¹ * t) = rep t := congrArg Quotient.out (Quotient.sound
      (s := QuotientGroup.rightRel p.range) (QuotientGroup.rightRel_apply.2 ⟨g, by simp⟩))
    refine ⟨hp (mul_right_cancel (b := rep t) ?_), h⟩
    rw [map_mul, map_inv, mul_assoc, hrt]
    conv_lhs => rw [← h]
    rw [hrt]
  have hval : ∀ x t, ∃ f, ι f = (σ (rt t))⁻¹ * x * σ (rt ((p (π x))⁻¹ * t)) := fun x t =>
    MonoidHom.mem_range.1 (hker ▸ MonoidHom.mem_ker.2 (by
      rw [map_mul, map_mul, map_inv, hσ, hσ, (hshift _ _).1]
      group))
  choose val hval using hval
  let Θ : E → P → V := fun x t => (val x t).toAdd (rep t)
  have hmul : ∀ x y t, Θ (x * y) t = Θ x t + Θ y ((p (π x))⁻¹ * t) := fun x y t => by
    have h : val (x * y) t = val x t * val y ((p (π x))⁻¹ * t) := hι <| by
      rw [map_mul ι, hval, hval, hval,
        show (p (π (x * y)))⁻¹ * t = (p (π y))⁻¹ * ((p (π x))⁻¹ * t) by simp [mul_assoc]]
      group
    show (val (x * y) t).toAdd (rep t) = _ + (val y _).toAdd (rep _)
    rw [h, (hshift _ _).2]
    rfl
  have hι' : ∀ f t, Θ (ι (.ofAdd f)) t = f t := fun f t => by
    have hπι : π (ι (.ofAdd f)) = 1 := MonoidHom.mem_ker.1 (hker ▸ ⟨_, rfl⟩)
    have h : val (ι (.ofAdd f)) t = .ofAdd fun t' => f ((p (π (σ (rt t))⁻¹))⁻¹ * t') := hι <| by
      rw [hval, hπι, map_one, inv_one, one_mul, ← hconj, inv_inv]
    show (val _ t).toAdd (rep t) = f t
    rw [h, map_inv, map_inv, inv_inv, hσ, toAdd_ofAdd, hrt]
  let S : Subgroup E :=
    { carrier := {x | ∀ t, Θ x t = 0}
      one_mem' := fun t => by simpa using hι' 0 t
      mul_mem' := fun {a b} ha hb t => by rw [hmul, ha, hb, add_zero]
      inv_mem' := fun {a} ha t => by
        have h := hmul a a⁻¹ (p (π a) * t)
        rw [mul_inv_cancel, ha, inv_mul_cancel_left, zero_add] at h
        rw [← h, ← map_one ι, ← ofAdd_zero, hι']
        rfl }
  obtain ⟨s, hs, -⟩ := exists_section_of_subgroup π S (fun x hx h1 => by
      obtain ⟨f, rfl⟩ : x ∈ ι.range := hker ▸ MonoidHom.mem_ker.2 h1
      rw [show f = 1 from Multiplicative.toAdd.injective (funext fun t => ?_), map_one]
      exact (hι' f.toAdd t).symm.trans (hx t))
    (fun g => ⟨ι (.ofAdd fun t => -Θ (σ g) t) * σ g, fun t => by
        rw [hmul, hι', MonoidHom.mem_ker.1 (hker ▸ ⟨_, rfl⟩ : ι _ ∈ π.ker), map_one, inv_one,
          one_mul, neg_add_cancel],
      by rw [map_mul, hσ, MonoidHom.mem_ker.1 (hker ▸ ⟨_, rfl⟩ : ι _ ∈ π.ker), one_mul]⟩)
  exact ⟨s, hs, isEmptyElim⟩

/-- **Sections pass up a filling.** -/
theorem HasSections.of_quotient {w : G} (hw : IsAsphericalRelator w) {π₀ : G →* G'}
    (hπ₀ : Function.Surjective π₀) (hker₀ : π₀.ker = Subgroup.normalClosure {w})
    {p' : G' →* P} {e : J → G} (h : HasSections p' (π₀ ∘ e)) :
    HasSections (p'.comp π₀) (fun j : Option J => j.elim w e) := by
  intro E V _ _ π ι hπ hι hker hconj r hr
  have hπ₀w : π₀ w = 1 := MonoidHom.mem_ker.1 (hker₀ ▸ Subgroup.subset_normalClosure rfl)
  have hmeet : Subgroup.normalClosure {r none} ⊓ π.ker = ⊥ := hw E π hπ _ (hr none) fun k hk => by
    obtain ⟨f, rfl⟩ : k ∈ ι.range := hker ▸ hk
    refine (Commute.symm ?_ : Commute (ι f) (r none))
    have h := hconj (r none) f.toAdd
    simp only [hr, Option.elim_none, MonoidHom.comp_apply, hπ₀w, map_one, inv_one,
      mul_inv_eq_iff_eq_mul] at h
    simpa [Commute, SemiconjBy] using h
  set S₀ := Subgroup.normalClosure {r none}
  have hmap : S₀.map π = π₀.ker := by
    rw [hker₀, Subgroup.map_normalClosure _ _ hπ, Set.image_singleton, hr]
    rfl
  let π' : E ⧸ S₀ →* G' := QuotientGroup.lift S₀ (π₀.comp π) fun x hx =>
    (MonoidHom.mem_ker.1 (hmap ▸ ⟨x, hx, rfl⟩ : π x ∈ π₀.ker))
  obtain ⟨s', hs', hs'r⟩ := h (E ⧸ S₀) V π' ((QuotientGroup.mk' S₀).comp ι)
    (fun g' => by
      obtain ⟨g, rfl⟩ := hπ₀ g'
      obtain ⟨x, rfl⟩ := hπ g
      exact ⟨x, rfl⟩)
    ((injective_iff_map_eq_one _).2 fun f hf => hι (by
      rw [map_one]
      refine Subgroup.mem_bot.1 (hmeet ▸ ⟨(QuotientGroup.eq_one_iff _).1 hf, ?_⟩)
      exact hker.symm ▸ ⟨f, rfl⟩))
    (by
      ext x
      induction x using QuotientGroup.induction_on with
      | _ x =>
        constructor
        · intro hx
          obtain ⟨n, hn, he⟩ : π x ∈ S₀.map π := hmap.symm ▸ hx
          obtain ⟨f, hf⟩ : n⁻¹ * x ∈ ι.range :=
            hker ▸ MonoidHom.mem_ker.2 (by rw [map_mul, map_inv, he, inv_mul_cancel])
          exact ⟨f, QuotientGroup.eq.2 (by
            rw [hf]; simpa [mul_assoc] using Subgroup.Normal.conj_mem inferInstance n hn x⁻¹)⟩
        · rintro ⟨f, hf⟩
          rw [← hf]
          show π₀ (π (ι f)) = 1
          rw [MonoidHom.mem_ker.1 (hker ▸ ⟨f, rfl⟩ : ι f ∈ π.ker), map_one])
    (fun x f => by
      induction x using QuotientGroup.induction_on with
      | _ x => exact congrArg (QuotientGroup.mk' S₀) (hconj x f))
    (fun j => QuotientGroup.mk' S₀ (r (some j))) fun j => congrArg π₀ (hr (some j))
  obtain ⟨s, hs, hsS⟩ := exists_section_of_subgroup π
    (((QuotientGroup.mk' S₀).eqLocus (s'.comp (π₀.comp π))))
    (fun x hx h1 => Subgroup.mem_bot.1 (hmeet ▸ ⟨(QuotientGroup.eq_one_iff _).1
      (hx.trans (by simp [h1])), h1⟩))
    (fun g => by
      obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective S₀ (s' (π₀ g))
      have he : π₀ (π y) = π₀ g := by
        have := DFunLike.congr_fun hs' (π₀ g)
        rw [MonoidHom.comp_apply, ← hy] at this
        exact this
      obtain ⟨n, hn, hπn⟩ : (π y)⁻¹ * g ∈ S₀.map π :=
        hmap.symm ▸ MonoidHom.mem_ker.2 (by rw [map_mul, map_inv, he, inv_mul_cancel])
      refine ⟨y * n, ?_, by rw [map_mul, hπn, mul_inv_cancel_left]⟩
      show QuotientGroup.mk' S₀ (y * n) = s' (π₀ (π (y * n)))
      rw [map_mul π, hπn, mul_inv_cancel_left, ← hy, map_mul,
        (QuotientGroup.eq_one_iff n).2 hn |> (id : _ → QuotientGroup.mk' S₀ n = 1), mul_one])
  refine ⟨s, hs, fun j => ?_⟩
  show s (j.elim w e) = r j
  rw [show j.elim w e = π (r j) from (hr j).symm]
  refine hsS _ ?_
  show QuotientGroup.mk' S₀ (r j) = s' (π₀ (π (r j)))
  rw [hr]
  cases j with
  | none =>
    simp only [Option.elim_none, hπ₀w, map_one]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  | some j => exact (hs'r j).symm

/-- Sections restrict to fewer marked elements. -/
theorem HasSections.restrict {p : G →* P} {e : J → G} (h : HasSections p e) {K : Type*} (i : K → J)
    (hi : Function.Injective i) : HasSections p (e ∘ i) := by
  intro E V _ _ π ι hπ hι hker hconj r hr
  choose x hx using fun j => hπ (e j)
  classical
  obtain ⟨s, hs, hsr⟩ := h E V π ι hπ hι hker hconj (Function.extend i r x) fun j => by
    rcases em (∃ k, i k = j) with ⟨k, rfl⟩ | hj
    · rw [hi.extend_apply, hr]; rfl
    · rw [Function.extend_apply' _ _ _ hj, hx]
  exact ⟨s, hs, fun k => (hsr (i k)).trans (hi.extend_apply _ _ _)⟩

/-- The group of the lifts of a homomorphism. -/
def pullback {A B C : Type*} [Group A] [Group B] [Group C] (φ : A →* C) (q : B →* C) :
    Subgroup (A × B) :=
  (φ.comp (MonoidHom.fst A B)).eqLocus (q.comp (MonoidHom.snd A B))

variable {N N₀ V : Type u} [Group N] [Group N₀] [AddCommGroup V]
  {κ : Multiplicative V →* N} (hκ : ∀ v n, Commute (κ v) n) (hκinj : Function.Injective κ)
  {q : N →* N₀} (hq : Function.Surjective q) (hker : ∀ n, q n = 1 ↔ n ∈ κ.range)

/-- Functions with central values, as a homomorphism. -/
def fibreHom (κ : Multiplicative V →* N) : Multiplicative (P → V) →* N ≀ᵣ P :=
  MonoidHom.mk' (fun f => fibre κ f.toAdd) fun f g => fibre_add κ f.toAdd g.toAdd

include hκ hκinj hq hker in
/-- **Lifts.** Homomorphisms over `p` lift through central extensions of the base, with given
values on the marked elements. -/
theorem HasSections.exists_lift {p : G →* P} {e : J → G} (h : HasSections p e)
    (φ : G →* N₀ ≀ᵣ P) (hφ : ∀ g, (φ g).right = p g) (y : J → N ≀ᵣ P)
    (hy : ∀ j, mapBase q (y j) = φ (e j)) :
    ∃ ψ : G →* N ≀ᵣ P, (mapBase q).comp ψ = φ ∧ ∀ j, ψ (e j) = y j := by
  set E := pullback φ (mapBase q : N ≀ᵣ P →* _)
  have hr : ∀ x : E, (x.1.2).right = p x.1.1 := fun x => by
    rw [← hφ, show φ x.1.1 = mapBase q x.1.2 from x.2, mapBase_right]
  let ι : Multiplicative (P → V) →* E := ((MonoidHom.prod 1 (fibreHom κ)).codRestrict E fun f => by
    show φ 1 = mapBase q (fibre κ f.toAdd)
    ext t
    · simp [(hker _).2 ⟨_, rfl⟩]
    · simp)
  obtain ⟨s, hs, hsj⟩ := h E V ((MonoidHom.fst _ _).comp E.subtype) ι
    (fun g => by
      choose t ht using fun x => hq ((φ g).left x)
      exact ⟨⟨(g, ⟨t, p g⟩), by
        show φ g = mapBase q _
        ext x <;> simp [ht, hφ]⟩, rfl⟩)
    (fun f f' hf => Multiplicative.toAdd.injective (fibre_injective κ hκinj
      (congrArg Prod.snd (congrArg Subtype.val hf))))
    (by
      ext x
      refine ⟨fun hx => ?_, ?_⟩
      · have h1 : x.1.1 = 1 := hx
        have h2 : mapBase q x.1.2 = 1 := by
          rw [← show φ x.1.1 = mapBase q x.1.2 from x.2, h1, map_one]
        have hl : ∀ t, ∃ v, κ (.ofAdd v) = x.1.2.left t := fun t => by
          obtain ⟨v, hv⟩ := (hker _).1 (congrFun (congrArg RegularWreathProduct.left h2) t)
          exact ⟨v.toAdd, hv⟩
        choose f hf using hl
        refine ⟨.ofAdd f, Subtype.ext (Prod.ext h1.symm ?_)⟩
        show fibre κ f = x.1.2
        ext t
        · simp [hf]
        · simp [hr x, h1]
      · rintro ⟨f, rfl⟩
        rfl)
    (fun x f => Subtype.ext (Prod.ext (by simp [ι]) (by
      show x.1.2 * fibre κ f * x.1.2⁻¹ = fibre κ _
      rw [mul_fibre hκ, mul_inv_cancel_right, hr x]
      rfl)))
    (fun j => ⟨(e j, y j), (hy j).symm⟩) fun _ => rfl
  refine ⟨(MonoidHom.snd _ _).comp (E.subtype.comp s), MonoidHom.ext fun g => ?_,
    fun j => by simp [hsj]⟩
  have h1 : ((s g).1).1 = g := DFunLike.congr_fun hs g
  exact (show φ _ = mapBase q _ from (s g).2).symm.trans (congrArg φ h1)

/-- **Cocycles with given values.** -/
theorem HasSections.exists_cocycle {p : G →* P} {e : J → G} (h : HasSections p e)
    (he : ∀ j, p (e j) = 1) (f : J → P → V) :
    ∃ d : G → P → V, IsCocycle p d ∧ ∀ j, d (e j) = f j := by
  obtain ⟨ψ, hψ, hψe⟩ := h.exists_lift (κ := MonoidHom.id (Multiplicative V))
    (fun v w => Commute.all v w) Function.injective_id (q := (1 : Multiplicative V →* PUnit.{u + 1}))
    (fun _ => ⟨1, rfl⟩) (fun n => iff_of_true rfl ⟨n, rfl⟩)
    (RegularWreathProduct.inl.comp p) (fun _ => rfl) (fun j => fibre (MonoidHom.id _) (f j))
    (fun j => by ext t; simp [he])
  have hright : ∀ g, (ψ g).right = p g := fun g =>
    congrArg RegularWreathProduct.right (DFunLike.congr_fun hψ g)
  refine ⟨fun g x => ((ψ g).left x).toAdd, fun g g' x => ?_, fun j => ?_⟩
  · simp [hright]
  · funext x
    simp [hψe]

end Manifold3.CyclicSurgery.Tower
