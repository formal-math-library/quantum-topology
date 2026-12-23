/-
Lakes under a disc of faces of a planar map.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PlanarSubdisc
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide

/-!
# Lakes under a disc of faces

A disc of faces of a planar map may lie on whole lakes of a patterned complex, mates on mates. Then
the lakes under it are joined by their regions and edges, and their regions, inner edges and inner
vertices have the Euler count of an open disc.

## Main results

* `PatternedComplex.eqvGen_of_faceDisc`: the lakes are joined.
* `PatternedComplex.card_of_faceDisc`: the count.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness

open Equiv Function

/-- The cycles inside a set, counted in a set of points that is mapped onto their union. -/
theorem card_cycles_inside {α β : Type*} [Finite α] [Finite β] {f : Perm α} {g : Perm β}
    {H : α → Prop} {M : β → Prop} (hM : ∀ d, M d → M (g d)) (ι : {d // M d} → α)
    (hinj : Injective ι) (hfg : ∀ d, f (ι d) = ι ⟨g d.1, hM _ d.2⟩)
    (hrange : ∀ x, (∀ n : ℕ, H ((f ^ n) x)) ↔ ∃ d, ι d = x) :
    Nat.card {q : Quotient (Perm.SameCycle.setoid f) // ∀ x, Quotient.mk _ x = q → H x} =
      Nat.card (Quotient ((Perm.SameCycle.setoid g).comap
        (Subtype.val : {d // M d} → β))) := by
  have hMn : ∀ (n : ℕ) d, M d → M ((g ^ n) d) := fun n d hd => by
    induction n with
    | zero => exact hd
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hM _ ih
  have hpow : ∀ (n : ℕ) (d : {d // M d}), (f ^ n) (ι d) = ι ⟨(g ^ n) d.1, hMn n d.1 d.2⟩ := by
    intro n d
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ', Perm.mul_apply, ih, hfg]
  refine (Nat.card_eq_of_bijective (Quotient.lift (fun d : {d // M d} =>
    (⟨⟦ι d⟧, fun x hx => ?_⟩ :
      {q : Quotient (Perm.SameCycle.setoid f) // ∀ x, Quotient.mk _ x = q → H x}))
    fun d e hde => ?_) ⟨?_, ?_⟩).symm
  · obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq (Quotient.exact hx).symm
    exact (hrange (ι d)).2 ⟨d, rfl⟩ n
  · obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq hde
    refine Subtype.ext (Quotient.sound ⟨(n : ℕ), ?_⟩)
    rw [zpow_natCast, hpow]
    exact congrArg ι (Subtype.ext hn)
  · rintro ⟨d⟩ ⟨e⟩ h
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq (Quotient.exact (congrArg Subtype.val h))
    rw [hpow] at hn
    exact Quotient.sound ⟨(n : ℕ), by
      rw [zpow_natCast]; exact congrArg Subtype.val (hinj hn)⟩
  · rintro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨d, rfl⟩ := (hrange x).1 fun n => hq _ (Quotient.sound
      (Perm.SameCycle.symm ⟨(n : ℕ), zpow_natCast f n ▸ rfl⟩))
    exact ⟨⟦d⟧, rfl⟩

namespace PatternedComplex

open StateCircles

variable {X : PatternedComplex}

open scoped Classical in
/-- Lakes under a disc of faces are joined by their regions and the edges between them. -/
theorem eqvGen_of_faceDisc {T : Type*} {a m : Perm T} {F : Finset T}
    (hjoin : ∀ x y, (x ∈ F ↔ y ∈ F) → faceJoinSetoid a m (· ∈ F) x y) (φ : T → Fin X.size)
    (hφa : ∀ x ∈ F, φ (a x) = X.next (φ x))
    (hmate : ∀ x ∈ F, m x ∈ F → φ (m x) = X.boundaryMate (φ x)) :
    ∀ d ∈ F.image φ, ∀ e ∈ F.image φ, Relation.EqvGen
      (fun x y => x ∈ F.image φ ∧ y ∈ F.image φ ∧ (y = X.next x ∨ y = X.boundaryMate x)) d e := by
  intro d hd e he
  set A := F.image φ with hA
  have hmemA : ∀ {d}, d ∈ A ↔ ∃ x ∈ F, φ x = d := fun {d} => Finset.mem_image
  obtain ⟨x, hx, rfl⟩ := hmemA.1 hd
  obtain ⟨y, hy, rfl⟩ := hmemA.1 he
  let J := Relation.EqvGen
    (fun u v => u ∈ A ∧ v ∈ A ∧ (v = X.next u ∨ v = X.boundaryMate u))
  suffices key : ∀ u v, faceJoinSetoid a m (· ∈ F) u v →
      (u ∈ F ↔ v ∈ F) ∧ (u ∈ F → J (φ u) (φ v)) from
    (key x y (hjoin x y (iff_of_true hx hy))).2 hx
  intro u v huv
  induction huv with
  | rel u v huv =>
    refine ⟨huv.1, fun hu => .rel _ _ ⟨hmemA.2 ⟨u, hu, rfl⟩,
      hmemA.2 ⟨v, huv.1.1 hu, rfl⟩, ?_⟩⟩
    rcases huv.2 with rfl | rfl
    · exact Or.inl (hφa u hu)
    · exact Or.inr (hmate u hu (huv.1.1 hu))
  | refl => exact ⟨Iff.rfl, fun _ => .refl _⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, fun hu => .symm _ _ (ih.2 (ih.1.2 hu))⟩
  | trans _ _ _ _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hu => .trans _ _ _ (ih.2 hu) (ih'.2 (ih.1.1 hu))⟩

open scoped Classical in
/-- The inner vertices of a disc of faces on whole lakes are the turns that stay in the lakes. -/
theorem card_vertices_of_faceDisc {T : Type*} [Finite T] {a m : Perm T} {F : Finset T}
    (hFa : ∀ x, a x ∈ F ↔ x ∈ F) (φ : T → Fin X.size)
    (hφa : ∀ x ∈ F, φ (a x) = X.next (φ x))
    (hmate : ∀ x ∈ F, (X.boundaryMate (φ x) ∈ F.image φ ↔ m x ∈ F) ∧
      (m x ∈ F → φ (m x) = X.boundaryMate (φ x)))
    (ι : ∀ d ∈ F.image φ, T) (hιF : ∀ d hd, ι d hd ∈ F) (hιd : ∀ d hd, φ (ι d hd) = d)
    (hιeq : ∀ {x : T} (d) (hd : d ∈ F.image φ), x ∈ F → φ x = d → x = ι d hd)
    (hιm : ∀ d hd hd', m (ι d hd) = ι (X.boundaryMate d) hd')
    (hιa : ∀ d hd hd', a (ι d hd) = ι (X.next d) hd') :
    Nat.card {q : Quotient (Perm.SameCycle.setoid (a * m)) //
        ∀ x, Quotient.mk _ x = q → x ∈ F} =
      Nat.card (Quotient ((Perm.SameCycle.setoid X.turn).comap (Subtype.val :
        {d // ∀ n, (⇑X.turn)^[n] d ∈ F.image φ ∧
          X.boundaryMate ((⇑X.turn)^[n] d) ∈ F.image φ} → Fin X.size))) := by
  classical
  have hmemA : ∀ {d}, d ∈ F.image φ ↔ ∃ x ∈ F, φ x = d := fun {d} => Finset.mem_image
  refine card_cycles_inside (fun d hd n => by rw [← iterate_succ_apply]; exact hd (n + 1))
    (fun d => ι d.1 (d.2 0).1) ?_ (fun d => ?_) fun x => ?_
  · exact fun d e he => Subtype.ext ((hιd d.1 (d.2 0).1).symm.trans
      ((congrArg φ he).trans (hιd e.1 (e.2 0).1)))
  · rw [Perm.mul_apply, hιm d.1 (d.2 0).1 (d.2 0).2]
    exact hιa _ _ _
  constructor
  · intro hall
    have hh : ∀ n : ℕ, ((a * m) ^ n) x ∈ F ∧ m (((a * m) ^ n) x) ∈ F ∧
        φ (((a * m) ^ n) x) = (⇑X.turn)^[n] (φ x) := by
      intro n
      have hn := hall n
      have hn1 := hall (n + 1)
      rw [pow_succ', Perm.mul_apply, Perm.mul_apply, hFa] at hn1
      refine ⟨hn, hn1, ?_⟩
      clear hn hn1
      induction n with
      | zero => rfl
      | succ n ih =>
        have hn := hall n
        have hn1 := hall (n + 1)
        rw [pow_succ', Perm.mul_apply, Perm.mul_apply, hFa] at hn1
        rw [pow_succ', Perm.mul_apply, Perm.mul_apply]
        refine Eq.trans ?_ (iterate_succ_apply' X.turn n (φ x)).symm
        rw [← ih]
        show φ (a (m _)) = X.next (X.boundaryMate _)
        rw [hφa _ hn1]
        exact congrArg X.next ((hmate _ hn).2 hn1)
    refine ⟨⟨(φ x), fun n => ?_⟩, (hιeq _ _ (hall 0) rfl).symm⟩
    obtain ⟨hn, hn1, e⟩ := hh n
    rw [← e]
    exact ⟨hmemA.2 ⟨_, hn, rfl⟩, (hmate _ hn).1.2 hn1⟩
  · rintro ⟨d, rfl⟩ n
    have hh : ∃ hd', ((a * m) ^ n) (ι d.1 (d.2 0).1) = ι ((⇑X.turn)^[n] d.1) hd' := by
      induction n with
      | zero => exact ⟨(d.2 0).1, rfl⟩
      | succ n ih =>
        obtain ⟨hd', e⟩ := ih
        refine ⟨(d.2 (n + 1)).1, ?_⟩
        rw [pow_succ', Perm.mul_apply, e, Perm.mul_apply, hιm _ hd' (d.2 n).2,
        hιa _ _ (show X.turn ((⇑X.turn)^[n] d.1) ∈ F.image φ by
            rw [← iterate_succ_apply' X.turn n]; exact (d.2 (n + 1)).1)]
        congr 1
        exact (iterate_succ_apply' X.turn n d.1).symm
    obtain ⟨hd', e⟩ := hh
    rw [e]
    exact hιF _ _

open scoped Classical in
/-- A disc of faces of a planar map that lies on whole lakes, mates on mates, gives lakes with the
Euler count of an open disc. -/
theorem card_of_faceDisc {T : Type*} [Fintype T] {a m : Perm T} (hmm : ∀ x, m (m x) = x)
    (hne : ∀ x, m x ≠ x) (hconn : ∀ x y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid m) x y)
    (hplanar : Nat.card (Quotient (Perm.SameCycle.setoid m)) + 2 ≤
      Nat.card (Quotient (Perm.SameCycle.setoid (a * m))) +
        Nat.card (Quotient (Perm.SameCycle.setoid a)))
    {F : Finset T} (hFa : ∀ x, a x ∈ F ↔ x ∈ F)
    (hjoin : ∀ x y, (x ∈ F ↔ y ∈ F) → faceJoinSetoid a m (· ∈ F) x y) {r z : T} (hrF : r ∈ F)
    (hFz : z ∉ F) (φ : T → Fin X.size) (hinj : Set.InjOn φ ↑F)
    (hφa : ∀ x ∈ F, φ (a x) = X.next (φ x))
    (hmate : ∀ x ∈ F, (X.boundaryMate (φ x) ∈ F.image φ ↔ m x ∈ F) ∧
      (m x ∈ F → φ (m x) = X.boundaryMate (φ x)))
    (hk : ∀ x ∈ F, X.kind (φ x) ≠ .glued) :
    2 * Nat.card (Quotient ((Perm.SameCycle.setoid X.next).comap
        (Subtype.val : {d // d ∈ F.image φ} → Fin X.size))) +
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid X.turn).comap (Subtype.val :
        {d // ∀ n, (⇑X.turn)^[n] d ∈ F.image φ ∧ X.boundaryMate ((⇑X.turn)^[n] d) ∈ F.image φ} →
          Fin X.size))) =
    Nat.card {d // d ∈ F.image φ ∧ X.boundaryMate d ∈ F.image φ} + 2 := by
  have key := card_inner_of_planar hmm hne hconn hplanar (H := (· ∈ F)) hFa hjoin hrF hFz
  set A := F.image φ with hA
  have hmemA : ∀ {d}, d ∈ A ↔ ∃ x ∈ F, φ x = d := fun {d} => Finset.mem_image
  have hnext : ∀ d ∈ A, X.next d ∈ A := fun d hd => by
    obtain ⟨x, hx, rfl⟩ := hmemA.1 hd
    exact hmemA.2 ⟨a x, (hFa x).2 hx, hφa x hx⟩
  choose ι hιF hιd using fun d hd => hmemA.1 (show d ∈ A from hd)
  have hιeq : ∀ {x : T} {d} (hd : d ∈ A), x ∈ F → φ x = d → x = ι d hd := fun hd hx e =>
    hinj hx (hιF _ hd) (e.trans (hιd _ hd).symm)
  have hιm : ∀ d (hd : d ∈ A) (hd' : X.boundaryMate d ∈ A),
      m (ι d hd) = ι (X.boundaryMate d) hd' := fun d hd hd' => by
    have h' := (hmate _ (hιF d hd)).1.1 (by rwa [hιd])
    exact hιeq hd' h' (((hmate _ (hιF d hd)).2 h').trans (by rw [hιd]))
  have hιa : ∀ d (hd : d ∈ A), a (ι d hd) = ι (X.next d) (hnext d hd) := fun d hd =>
    hιeq _ ((hFa _).2 (hιF d hd)) (by rw [hφa _ (hιF d hd), hιd])
  have hFc : Nat.card {q : Quotient (Perm.SameCycle.setoid a) //
        ∀ x, Quotient.mk _ x = q → x ∈ F} =
      Nat.card (Quotient ((Perm.SameCycle.setoid X.next).comap
        (Subtype.val : {d // d ∈ A} → Fin X.size))) := by
    refine card_cycles_inside hnext (fun d => ι d.1 d.2) ?_ (fun d => hιa d.1 d.2) fun x => ?_
    · exact fun d e he => Subtype.ext ((hιd d.1 d.2).symm.trans
        ((congrArg φ he).trans (hιd e.1 e.2)))
    refine ⟨fun hall => ⟨⟨(φ x), hmemA.2 ⟨x, hall 0, rfl⟩⟩, (hιeq _ (hall 0) rfl).symm⟩, ?_⟩
    rintro ⟨d, rfl⟩ n
    induction n with
    | zero => exact hιF _ _
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact (hFa _).2 ih
  have hE : 2 * Nat.card {q : Quotient (Perm.SameCycle.setoid m) //
        ∀ x, Quotient.mk _ x = q → x ∈ F} = Nat.card {d // d ∈ A ∧ X.boundaryMate d ∈ A} := by
    have hM : ∀ d, d ∈ A ∧ X.boundaryMate d ∈ A →
        X.boundaryMate d ∈ A ∧ X.boundaryMate (X.boundaryMate d) ∈ A := fun d hd =>
      ⟨hd.2, by rw [boundaryMate_boundaryMate]; exact hd.1⟩
    have hM' : ∀ d, (X.boundaryMate d ∈ A ∧ X.boundaryMate (X.boundaryMate d) ∈ A) ↔
        (d ∈ A ∧ X.boundaryMate d ∈ A) := fun d => by
      rw [boundaryMate_boundaryMate]; exact and_comm
    rw [card_cycles_inside (g := X.boundaryMate) hM (fun d => ι d.1 d.2.1) ?_
      (fun d => hιm d.1 d.2.1 d.2.2) fun x => ?_,
      ← card_cycles_subtypePerm X.boundaryMate (p := fun d => d ∈ A ∧ X.boundaryMate d ∈ A) hM']
    · refine two_mul_card_cycles_of_involutive (fun d => Subtype.ext (boundaryMate_boundaryMate _))
        fun d e => ?_
      obtain ⟨x, hx, hxd⟩ := hmemA.1 d.2.1
      exact boundaryMate_ne (hxd ▸ hk x hx) (congrArg Subtype.val e)
    · exact fun d e he => Subtype.ext ((hιd d.1 d.2.1).symm.trans
        ((congrArg φ he).trans (hιd e.1 e.2.1)))
    refine ⟨fun hall => ?_, ?_⟩
    · have h1 : m x ∈ F := by simpa using hall 1
      have hA : X.boundaryMate (φ x) ∈ A := (hmate x (hall 0)).1.2 h1
      exact ⟨⟨(φ x), hmemA.2 ⟨x, hall 0, rfl⟩, hA⟩, (hιeq _ (hall 0) rfl).symm⟩
    · rintro ⟨d, rfl⟩ n
      have hor : ∀ k : ℕ, (m ^ k) (ι d.1 d.2.1) = ι d.1 d.2.1 ∨
          (m ^ k) (ι d.1 d.2.1) = m (ι d.1 d.2.1) := fun k => by
        induction k with
        | zero => exact Or.inl rfl
        | succ k ih =>
          rw [pow_succ', Perm.mul_apply]
          rcases ih with e | e <;> rw [e]
          · exact Or.inr rfl
          · exact Or.inl (hmm _)
      rcases hor n with e | e <;> rw [e]
      · exact hιF _ _
      · rw [hιm d.1 d.2.1 d.2.2]
        exact hιF _ _
  rw [hFc, card_vertices_of_faceDisc hFa φ hφa hmate ι hιF hιd
    (fun d hd => hιeq hd) hιm fun d hd _ => hιa d hd] at key
  omega

end PatternedComplex

end NormalSurfaces.Knottedness
