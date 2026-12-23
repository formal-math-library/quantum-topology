/-
Patches with named vertices.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Exchange
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Patches with named vertices

When the vertices of a patch have names, a face is known by the names of its three vertices:
every such triangle of names occurs at exactly two faces or ports, and these are paired by the
bijection of labels that keeps the names.  So a patch is the same as a family of named
tetrahedra, and local rewritings of such patches are rewritings of sets of sets of names.
-/

open Equiv

namespace TetrahedralGluing

namespace Patch

variable {α B U : Type}

/-- The names of the labels of a face or port. -/
def slotName (v : α → Fin 4 → U) (w : B → Fin 4 → U) : α × Fin 4 ⊕ B → Fin 4 → U :=
  Sum.elim (fun f => v f.1) w

variable [DecidableEq U] {v : α → Fin 4 → U} {w : B → Fin 4 → U}

/-- The names of the vertices of a face or port. -/
def slotTriangle (v : α → Fin 4 → U) (w : B → Fin 4 → U) (x : α × Fin 4 ⊕ B) : Finset U :=
  (Finset.univ.erase (portLabel x)).image (slotName v w x)

/-- The names single out the tetrahedra, and every triangle of names occurs at exactly two faces
or ports, at most one of them a port. -/
structure IsNamed (v : α → Fin 4 → U) (w : B → Fin 4 → U) : Prop where
  /-- The vertices of a tetrahedron have different names. -/
  injective : ∀ i, Function.Injective (v i)
  /-- The vertices of a port have different names. -/
  injOn_port : ∀ b, Set.InjOn (w b) {c | c ≠ 3}
  /-- A tetrahedron is known by its names. -/
  eq_of_image_eq : ∀ i j, Finset.univ.image (v i) = Finset.univ.image (v j) → i = j
  /-- A triangle of names occurs twice. -/
  exists_other : ∀ x, ∃ y, y ≠ x ∧ slotTriangle v w y = slotTriangle v w x
  /-- A triangle of names occurs no third time. -/
  other_unique : ∀ x y z, y ≠ x → z ≠ x → slotTriangle v w y = slotTriangle v w x →
    slotTriangle v w z = slotTriangle v w x → y = z
  /-- Two ports have different triangles. -/
  port_injective : ∀ b b', slotTriangle v w (.inr b) = slotTriangle v w (.inr b') → b = b'

namespace IsNamed

/-- Names are different off the label of a face or port. -/
theorem injOn (h : IsNamed v w) (x : α × Fin 4 ⊕ B) :
    Set.InjOn (slotName v w x) {c | c ≠ portLabel x} := by
  rcases x with f | b
  · exact (h.injective f.1).injOn
  · exact h.injOn_port b

/-- Bijections of labels that keep the names are equal. -/
theorem perm_eq (h : IsNamed v w) {x y : α × Fin 4 ⊕ B} {p q : Perm (Fin 4)}
    (hp : p (portLabel x) = portLabel y) (hq : q (portLabel x) = portLabel y)
    (hpn : ∀ c, c ≠ portLabel x → slotName v w y (p c) = slotName v w x c)
    (hqn : ∀ c, c ≠ portLabel x → slotName v w y (q c) = slotName v w x c) : p = q := by
  ext c
  by_cases hc : c = portLabel x
  · rw [hc, hp, hq]
  · exact congrArg Fin.val (h.injOn y (fun e => hc (p.injective (e.trans hp.symm)))
      (fun e => hc (q.injective (e.trans hq.symm))) ((hpn c hc).trans (hqn c hc).symm))

/-- Two faces or ports with one triangle of names have a bijection of labels keeping the names. -/
theorem exists_perm (h : IsNamed v w) {x y : α × Fin 4 ⊕ B}
    (ht : slotTriangle v w y = slotTriangle v w x) :
    ∃ p : Perm (Fin 4), p (portLabel x) = portLabel y ∧
      ∀ c, c ≠ portLabel x → slotName v w y (p c) = slotName v w x c := by
  have key : ∀ c, c ≠ portLabel x →
      ∃ d, d ≠ portLabel y ∧ slotName v w y d = slotName v w x c := by
    intro c hc
    have hm : slotName v w x c ∈ slotTriangle v w y := by
      rw [ht]
      exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩)
    obtain ⟨d, hd, hd'⟩ := Finset.mem_image.1 hm
    exact ⟨d, (Finset.mem_erase.1 hd).1, hd'⟩
  choose d hd hd' using key
  let g : Fin 4 → Fin 4 := fun c => if hc : c = portLabel x then portLabel y else d c hc
  have hg : Function.Injective g := by
    intro c c' e
    simp only [g] at e
    split_ifs at e with h1 h2 h2
    · exact h1.trans h2.symm
    · exact absurd e.symm (hd _ h2)
    · exact absurd e (hd _ h1)
    · exact h.injOn x h1 h2 (by rw [← hd' _ h1, e, hd' _ h2])
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg), ?_, fun c hc => ?_⟩
  · simp [g]
  · simp [g, hc, hd']

/-- A named family of tetrahedra is a patch whose pairing keeps the names. -/
theorem exists_patch (h : IsNamed v w) :
    ∃ P : Patch α B, ∀ x c, c ≠ portLabel x →
      slotName v w (P.partner x) (P.map x c) = slotName v w x c := by
  choose q hq hqt using h.exists_other
  choose p hp hpn using fun x => h.exists_perm (hqt x)
  have hqq : ∀ x, q (q x) = x := fun x =>
    h.other_unique (q x) _ _ (hq (q x)) (hq x).symm (hqt (q x)) (hqt x).symm
  have hleft : ∀ b, (q (.inr b)).isLeft = true := by
    intro b
    rcases hb : q (.inr b) with f | b'
    · rfl
    · refine absurd ?_ (hq (.inr b))
      have := hqt (.inr b)
      rw [hb] at this ⊢
      rw [h.port_injective _ _ this]
  refine ⟨⟨⟨q, p, hqq, hq, hp, fun x => ?_⟩, hleft⟩, fun x c hc => hpn x c hc⟩
  have hl : portLabel (q (q x)) = portLabel x := congrArg portLabel (hqq x)
  have hsymm : (p x)⁻¹ (portLabel (q x)) = portLabel x := Perm.inv_eq_iff_eq.2 (hp x).symm
  refine h.perm_eq (x := q x) (y := x) ((hp (q x)).trans hl) hsymm (fun c hc => ?_) fun c hc => ?_
  · rw [← hpn (q x) c hc, hqq]
  · have hc' : (p x)⁻¹ c ≠ portLabel x := fun e => hc (by
      rw [← hp x, ← e]
      simp)
    simpa using (hpn x _ hc').symm

end IsNamed

/-- The pairing of the patch keeps the names. -/
def IsNaming (P : Patch α B) (v : α → Fin 4 → U) (w : B → Fin 4 → U) : Prop :=
  IsNamed v w ∧
    ∀ x c, c ≠ portLabel x → slotName v w (P.partner x) (P.map x c) = slotName v w x c

namespace IsNaming

variable {P : Patch α B}

/-- Paired faces or ports have one triangle of names. -/
theorem slotTriangle_partner (h : P.IsNaming v w) (x : α × Fin 4 ⊕ B) :
    slotTriangle v w (P.partner x) = slotTriangle v w x := by
  ext u
  simp only [slotTriangle, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨c, rfl⟩ := (P.map x).surjective d
    have hc : c ≠ portLabel x := fun e => hd (by rw [e]; exact P.map_self x)
    exact ⟨c, hc, (h.2 x c hc).symm⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨P.map x c, fun e => hc ((P.map x).injective (e.trans (P.map_self x).symm)), h.2 x c hc⟩

/-- Another face or port with the triangle of names is the partner. -/
theorem partner_eq (h : P.IsNaming v w) {x y : α × Fin 4 ⊕ B} (hne : y ≠ x)
    (ht : slotTriangle v w y = slotTriangle v w x) : P.partner x = y :=
  h.1.other_unique x _ _ (P.partner_ne x) hne (h.slotTriangle_partner x) ht

/-- A bijection of labels that keeps the names is the one of the pairing. -/
theorem map_eq (h : P.IsNaming v w) {x y : α × Fin 4 ⊕ B} {p : Perm (Fin 4)}
    (hy : P.partner x = y) (hp : p (portLabel x) = portLabel y)
    (hpn : ∀ c, c ≠ portLabel x → slotName v w y (p c) = slotName v w x c) : P.map x = p := by
  subst hy
  exact h.1.perm_eq (P.map_self x) hp (h.2 x) hpn

/-- A face or port whose names are those of another through a bijection of labels is paired with
it by that bijection. -/
theorem pairing_eq (h : P.IsNaming v w) {x y : α × Fin 4 ⊕ B} (hne : y ≠ x) {p : Perm (Fin 4)}
    (hp : p (portLabel x) = portLabel y)
    (hpn : ∀ c, c ≠ portLabel x → slotName v w y (p c) = slotName v w x c) :
    P.partner x = y ∧ P.map x = p := by
  have ht : slotTriangle v w y = slotTriangle v w x := by
    ext u
    simp only [slotTriangle, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨c, rfl⟩ := p.surjective d
      have hc : c ≠ portLabel x := fun e => hd (by rw [e]; exact hp)
      exact ⟨c, hc, (hpn c hc).symm⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨p c, fun e => hc (p.injective (e.trans hp.symm)), hpn c hc⟩
  exact ⟨h.partner_eq hne ht, h.map_eq (h.partner_eq hne ht) hp hpn⟩

/-- Patches with the same named ports and the same sets of names of tetrahedra are isomorphic,
keeping the names. -/
theorem exists_iso {α' : Type} {Q : Patch α' B} {v' : α' → Fin 4 → U} (hP : P.IsNaming v w)
    (hQ : Q.IsNaming v' w)
    (h : ∀ i, ∃ j, Finset.univ.image (v' j) = Finset.univ.image (v i))
    (h' : ∀ j, ∃ i, Finset.univ.image (v i) = Finset.univ.image (v' j)) :
    ∃ (e : α ≃ α') (π : α → Perm (Fin 4)), (∀ i c, v' (e i) (π i c) = v i c) ∧
      let r : α × Fin 4 ⊕ B → (α' × Fin 4 ⊕ B) × Perm (Fin 4) :=
        Sum.elim (fun f => (.inl (e f.1, π f.1 f.2), π f.1)) fun b => (.inr b, 1)
      ∀ f : α × Fin 4, Q.partner (r (.inl f)).1 = (r (P.partner (.inl f))).1 ∧
        Q.map (r (.inl f)).1 = (r (P.partner (.inl f))).2 * P.map (.inl f) * (π f.1)⁻¹ := by
  choose e he using h
  choose d hd using h'
  let E : α ≃ α' := ⟨e, d, fun i => hP.1.eq_of_image_eq _ _ ((hd (e i)).trans (he i)),
    fun j => hQ.1.eq_of_image_eq _ _ ((he (d j)).trans (hd j))⟩
  have key : ∀ i c, ∃ a, v' (e i) a = v i c := fun i c => by
    have hm : v i c ∈ Finset.univ.image (v' (e i)) := by
      rw [he i]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
    simpa using hm
  choose g hg using key
  have hinj : ∀ i, Function.Injective (g i) := fun i c c' e' =>
    hP.1.injective i (by rw [← hg, ← hg, e'])
  let π : α → Perm (Fin 4) := fun i =>
    Equiv.ofBijective (g i) (Finite.injective_iff_bijective.1 (hinj i))
  refine ⟨E, π, hg, ?_⟩
  intro r f
  have rname : ∀ x c, slotName v' w (r x).1 ((r x).2 c) = slotName v w x c := by
    rintro (f' | b) c
    · exact hg f'.1 c
    · rfl
  have rlabel : ∀ x, (r x).2 (portLabel x) = portLabel (r x).1 := by
    rintro (f' | b) <;> rfl
  have rinj : Function.Injective fun x => (r x).1 := by
    rintro (f₁ | b) (f₂ | b') he <;> simp [r] at he ⊢
    · obtain ⟨h1, h2⟩ := he
      exact Prod.ext h1 ((π f₁.1).injective (by rw [h2, h1]))
    · exact he
  have hinv : ((r (.inl f)).2)⁻¹ (portLabel (r (.inl f)).1) = portLabel (.inl f : α × Fin 4 ⊕ B) :=
    Perm.inv_eq_iff_eq.2 (rlabel (.inl f)).symm
  refine hQ.pairing_eq (fun he' => P.partner_ne _ (rinj he')) ?_ fun c hc => ?_
  · rw [Perm.mul_apply, Perm.mul_apply, show (π f.1)⁻¹ = ((r (.inl f)).2)⁻¹ from rfl, hinv,
      P.map_self, rlabel]
  · have hc' : (π f.1)⁻¹ c ≠ portLabel (.inl f : α × Fin 4 ⊕ B) := fun e' => hc (by
      rw [← rlabel (.inl f), ← e']
      exact ((π f.1).apply_symm_apply c).symm)
    rw [Perm.mul_apply, Perm.mul_apply, rname, hP.2 _ _ hc']
    exact (rname (.inl f) _).symm.trans (by simp [r])

section Exchange

variable {γ αX αY BX τ : Type} {vγ : γ → Fin 4 → U} {vX : αX → Fin 4 → U} {vY : αY → Fin 4 → U}
  {P₀ : Patch (γ ⊕ αX) B} {Q₀ : Patch (γ ⊕ αY) B} {X : Patch αX BX} {Y : Patch αY BX}

/-- When a named patch contains tetrahedra named as an inner patch, and another has them
exchanged for a second inner patch with the same named ports, both are, in every surrounding,
the two inner patches in one surrounding. -/
theorem exists_assemble_eq (hP : P₀.IsNaming (Sum.elim vγ vX) w)
    (hQ : Q₀.IsNaming (Sum.elim vγ vY) w)
    (hX : ∀ f g, X.partner (.inl f) = .inl g →
      ∀ c, c ≠ f.2 → vX g.1 (X.map (.inl f) c) = vX f.1 c)
    (hY : ∀ f g, Y.partner (.inl f) = .inl g →
      ∀ c, c ≠ f.2 → vY g.1 (Y.map (.inl f) c) = vY f.1 c)
    (hXY : ∀ b c, c ≠ 3 → vX (X.portFace b).1 (X.map (.inr b) c) =
      vY (Y.portFace b).1 (Y.map (.inr b) c))
    (C : Context τ B) :
    ∃ C' : Context (τ ⊕ γ) BX,
      (P₀.assemble C).reindex (sumAssoc τ γ αX).symm = X.assemble C' ∧
        (Q₀.assemble C).reindex (sumAssoc τ γ αY).symm = Y.assemble C' := by
  have inner : ∀ {α' : Type} {R : Patch (γ ⊕ α') B} {vR : α' → Fin 4 → U} {Z : Patch α' BX},
      R.IsNaming (Sum.elim vγ vR) w → (∀ f g, Z.partner (.inl f) = .inl g →
        ∀ c, c ≠ f.2 → vR g.1 (Z.map (.inl f) c) = vR f.1 c) →
      ∀ i g, Z.partner (.inl i) = .inl g →
        R.partner (.inl (.inr i.1, i.2)) = .inl (.inr g.1, g.2) ∧
          R.map (.inl (.inr i.1, i.2)) = Z.map (.inl i) := by
    intro α' R vR Z hR hZ i g hig
    refine hR.pairing_eq (fun e => ?_) (by simpa [portLabel, hig] using Z.map_self (.inl i))
      fun c hc => hZ i g hig c hc
    simp only [Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq] at e
    exact Z.partner_ne _ (hig.trans (congrArg Sum.inl (Prod.ext e.1 e.2)))
  have hname : ∀ (y₀ : γ × Fin 4 ⊕ BX) c, c ≠ portLabel y₀ →
      slotName (Sum.elim vγ vY) w (.inl (Y.embed y₀).1) ((Y.embed y₀).2 c) =
        slotName (Sum.elim vγ vX) w (.inl (X.embed y₀).1) ((X.embed y₀).2 c) := by
    rintro (f | b) c hc
    · rfl
    · exact (hXY b c hc).symm
  have hkey : ∀ (z : γ × Fin 4 ⊕ BX) {x : (γ ⊕ αX) × Fin 4 ⊕ B} {p : Perm (Fin 4)},
      p (portLabel x) = (X.embed z).1.2 →
      (∀ c, c ≠ portLabel x →
        slotName (Sum.elim vγ vX) w (.inl (X.embed z).1) (p c) =
          slotName (Sum.elim vγ vX) w x c) →
      ((Y.embed z).2 * (X.embed z).2⁻¹ * p) (portLabel x) = (Y.embed z).1.2 ∧
      ∀ c, c ≠ portLabel x →
        slotName (Sum.elim vγ vY) w (.inl (Y.embed z).1) ((Y.embed z).2 * (X.embed z).2⁻¹ * p $ c) =
          slotName (Sum.elim vγ vX) w x c := by
    intro z x p hp hpn
    refine ⟨?_, fun c hc => ?_⟩
    · simp only [Perm.mul_apply, hp]
      rw [← X.embed_label z, Perm.inv_eq_iff_eq.2 rfl, Y.embed_label]
    · have hc' : (X.embed z).2⁻¹ (p c) ≠ portLabel z := fun e => hc
        (p.injective ((Perm.inv_eq_iff_eq.1 e).trans ((X.embed_label z).trans hp.symm)))
      rw [Perm.mul_apply, Perm.mul_apply, hname _ _ hc']
      simpa using hpn c hc
  refine Patch.exists_assemble_eq (inner hP hX) (inner hQ hY) (fun z z' hz => ?_)
    (fun b z hz => ?_) C
  · have hne : (.inl (Y.embed z').1 : (γ ⊕ αY) × Fin 4 ⊕ B) ≠ .inl (Y.embed z).1 := by
      intro e
      have := Y.classify_embed z'
      rw [Sum.inl_injective e, Y.classify_embed z] at this
      simp only [Sum.inl.injEq, Prod.mk.injEq] at this
      exact P₀.partner_ne _ (hz.trans (by rw [← this.1]))
    have hp := P₀.map_self (.inl (X.embed z).1)
    rw [hz] at hp
    obtain ⟨k1, k2⟩ := hkey z' (x := .inl (X.embed z).1) hp
      (fun c hc => by
        have := hP.2 _ c hc
        rwa [hz] at this)
    have hlab : (Y.embed z).2⁻¹ (Y.embed z).1.2 = portLabel z := by
      rw [← Y.embed_label z, Perm.inv_eq_iff_eq.2 rfl]
    refine hQ.pairing_eq hne ?_ fun c hc => ?_
    · change _ = (Y.embed z').1.2
      rw [Perm.mul_apply, show (Y.embed z).2⁻¹
          (portLabel (.inl (Y.embed z).1 : (γ ⊕ αY) × Fin 4 ⊕ B)) = portLabel z from hlab,
        Perm.mul_apply, X.embed_label z]
      exact k1
    · obtain ⟨i, rfl⟩ := (Y.embed z).2.surjective c
      have hi : i ≠ portLabel z := fun e => hc (by rw [e]; exact Y.embed_label z)
      have := k2 ((X.embed z).2 i) fun e =>
        hi ((X.embed z).2.injective (e.trans (X.embed_label z).symm))
      rw [hname z i hi, ← this]
      simp [mul_assoc]
  · have hp := P₀.map_self (.inr b)
    rw [hz] at hp
    obtain ⟨k1, k2⟩ := hkey z (x := .inr b) hp
      (fun c hc => by
        have := hP.2 _ c hc
        rwa [hz] at this)
    exact hQ.pairing_eq (by simp) k1 k2

end Exchange

end IsNaming

end Patch

end TetrahedralGluing
