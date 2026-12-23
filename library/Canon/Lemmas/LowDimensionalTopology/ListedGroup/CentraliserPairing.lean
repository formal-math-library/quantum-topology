/-
Pulled back pairings of a component as pairings on the centraliser of its mirror.
-/
import Canon.Lemmas.LowDimensionalTopology.BoundarySign.CupPairing
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.FixedTree
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.IsoSign
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.MirrorClasses
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.PairingClasses

/-!
# The sign of a map through the centralisers of the mirrors

The even centraliser of a mirror is the group of the closed walks at it.  A cocycle of the sides
is a homomorphism on it when closed walks with one element have one sum, and then the pairing of
the cocycles pulled back by a map that takes the mirror to a conjugate of another is the pairing
of two homomorphisms composed with the restriction of the map.  So two maps with conjugate images
of every mirror and one pairing on every such centraliser have the same colours and signs.

## Main results

* `LowDimensionalTopology.ListedGroup.exists_walkHom`, `LowDimensionalTopology.ListedGroup.exists_componentLabelling`.
* `LowDimensionalTopology.ListedGroup.MirrorKeepsColours.of_isConj`,
  `LowDimensionalTopology.ListedGroup.MirrorHasSign.of_cupPairing`.

This file contains auxiliary lemmas only.
-/

open LowDimensionalTopology.GraphGroup LowDimensionalTopology.BoundarySign
open NormalSurfaces.Conjugacy (walkVal)

noncomputable section

namespace LowDimensionalTopology.ListedGroup

section Group

variable {G G' : Type*} [Group G] [Group G'] {χ' : G' →* Multiplicative (ZMod 2)} {r : G}
  {r' z : G'}

/-- A map that takes an element to a conjugate of an odd involution restricts to the even
centralisers. -/
theorem exists_restriction (χ : G →* Multiplicative (ZMod 2)) (Φ : G →* G')
    (hr' : χ' r' = Multiplicative.ofAdd 1) (hr'2 : r' * r' = 1) (he : Φ r = z * r' * z⁻¹) :
    ∃ b : ↥(evenCentralizer χ r) →* ↥(evenCentralizer χ' r'),
      ∀ g, (b g : G') = z⁻¹ * Φ g * z * parityFix χ' r' (z⁻¹ * Φ g * z) := by
  have hcomm : ∀ g : ↥(evenCentralizer χ r), Commute (z⁻¹ * Φ g * z) r' := fun g => by
    have h := congrArg Φ (mem_evenCentralizer.1 g.2).1
    rw [map_mul, map_mul, he] at h
    rw [commute_iff_eq]
    calc z⁻¹ * Φ g * z * r' = z⁻¹ * (Φ g * (z * r' * z⁻¹)) * z := by group
      _ = r' * (z⁻¹ * Φ g * z) := by rw [h]; group
  have hfix : ∀ x, parityFix χ' r' x = 1 ∨ parityFix χ' r' x = r' := fun x => by
    unfold parityFix
    split
    exacts [Or.inl rfl, Or.inr rfl]
  have hmem : ∀ g : ↥(evenCentralizer χ r),
      z⁻¹ * Φ g * z * parityFix χ' r' (z⁻¹ * Φ g * z) ∈ evenCentralizer χ' r' := fun g => by
    refine mem_evenCentralizer.2 ⟨?_, map_mul_parityFix χ' hr' _⟩
    rcases hfix (z⁻¹ * Φ g * z) with h | h <;> rw [h]
    · simpa using (hcomm g).eq
    · rw [← mul_assoc, ← (hcomm g).eq, mul_assoc]
  refine ⟨MonoidHom.mk' (fun g => ⟨_, hmem g⟩) fun g k => Subtype.ext ?_, fun g => rfl⟩
  have hcases : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 :=
    show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide
  have hmul : z⁻¹ * Φ ↑(g * k) * z = z⁻¹ * Φ g * z * (z⁻¹ * Φ k * z) := by
    rw [Subgroup.coe_mul, map_mul]
    group
  change z⁻¹ * Φ ↑(g * k) * z * parityFix χ' r' (z⁻¹ * Φ ↑(g * k) * z) =
    z⁻¹ * Φ g * z * parityFix χ' r' (z⁻¹ * Φ g * z) *
      (z⁻¹ * Φ k * z * parityFix χ' r' (z⁻¹ * Φ k * z))
  rw [hmul]
  have hk := (hcomm k).eq
  generalize z⁻¹ * Φ g * z = p at *
  generalize z⁻¹ * Φ k * z = q at *
  have h1 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
    decide
  have h2 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
  simp only [parityFix, map_mul]
  rcases hcases (χ' p) with hp | hp <;> rcases hcases (χ' q) with hq | hq <;>
    simp only [hp, hq, h1, h2, one_mul, mul_one, if_true, if_false]
  · rw [mul_assoc]
  · rw [mul_assoc, hk, ← mul_assoc]
  · rw [mul_assoc p r', ← mul_assoc r' q, ← hk, mul_assoc q, hr'2, mul_one]

end Group

variable {c : ℕ × List (List ℕ)} {P L : List (List ℕ)} {a v w : ℕ}
  {π : listedGroup (mirrorPresentation c P L) →* Multiplicative (ZMod 2)}

/-- The even centraliser of a mirror is made of closed walks. -/
theorem exists_walk_of_mem_evenCentralizer (h : treeTest c a P = true)
    (hL : ∀ m ∈ L, ∃ M ∈ c.2, m ⊆ M) (hπ : ∀ g, π (mirrorIncl h L g) = 1)
    (hπm : π (mirrorVal c P L w) = Multiplicative.ofAdd 1) (hw : SameMember (c.1, L) w w)
    (u : ↥(evenCentralizer π (mirrorVal c P L w))) :
    ∃ l, isWalk (c.1, L) w w l ∧
      (u : listedGroup (mirrorPresentation c P L)) = mirrorIncl h L (walkElt c P l) := by
  obtain ⟨hu, heven⟩ := mem_evenCentralizer.1 u.2
  obtain ⟨l, hl, hl' | hl'⟩ := exists_walk_of_commute_mirrorVal h hL hw hu
  · exact ⟨l, hl, hl'⟩
  · rw [hl', map_mul, hπ, hπm, one_mul] at heven
    exact absurd heven (by decide)

/-- **A cocycle is a homomorphism on the even centraliser of a mirror.** -/
theorem exists_walkHom (h : treeTest c a P = true) (hL : ∀ m ∈ L, ∃ M ∈ c.2, m ⊆ M)
    (hπ : ∀ g, π (mirrorIncl h L g) = 1)
    (hπm : π (mirrorVal c P L w) = Multiplicative.ofAdd 1) (hw : SameMember (c.1, L) w w)
    {cc : ℕ → ℕ → ℤ} (hc : IsMemberCocycle (c.1, L) cc)
    (hsum : ∀ l l', isWalk (c.1, L) w w l → isWalk (c.1, L) w w l' →
      walkElt c P l = walkElt c P l' → walkSum cc l = walkSum cc l') :
    ∃ f : ↥(evenCentralizer π (mirrorVal c P L w)) →* Multiplicative ℤ,
      ∀ (u : ↥(evenCentralizer π (mirrorVal c P L w))) l, isWalk (c.1, L) w w l →
      (u : listedGroup (mirrorPresentation c P L)) = mirrorIncl h L (walkElt c P l) →
        (f u).toAdd = walkSum cc l := by
  have hinj : Function.Injective (mirrorIncl h L) :=
    Function.LeftInverse.injective (foldHom_mirrorIncl h)
  choose wl hwl hval using exists_walk_of_mem_evenCentralizer h hL hπ hπm hw
  have hu : ∀ (u : ↥(evenCentralizer π (mirrorVal c P L w))) l, isWalk (c.1, L) w w l →
      (u : listedGroup (mirrorPresentation c P L)) = mirrorIncl h L (walkElt c P l) →
      walkSum cc (wl u) = walkSum cc l := fun u l hl he =>
    hsum _ _ (hwl u) hl (hinj ((hval u).symm.trans he))
  refine ⟨MonoidHom.mk' (fun u => Multiplicative.ofAdd (walkSum cc (wl u))) fun u u' => ?_, hu⟩
  have happ := isWalk_append (hwl u) (hwl u')
  rw [hu (u * u') _ happ.1 (by
    rw [Subgroup.coe_mul, hval, hval, ← map_mul, ← walkElt_append (isWalk_of_sublist hL (hwl u))
      (isWalk_of_sublist hL (hwl u'))]), walkSum_append hc (hwl u) (hwl u'), ofAdd_add]

/-- **The loops of the pairs of a component label the sides in the centraliser of its mirror.** -/
theorem exists_componentLabelling (h : treeTest c a P = true)
    (hL : ∀ m ∈ L, ∃ M ∈ c.2, m ⊆ M) (hπ : ∀ g, π (mirrorIncl h L g) = 1)
    {Q : List (List ℕ)} (hQ : componentTest (c.1, L) v Q = true)
    (hU : ∀ u ∈ L, u.length = 3 ∧ ∀ x ∈ u, x ≤ c.1) :
    ∃ l : ℕ → ℕ → ↥(evenCentralizer π (mirrorVal c P L v)), IsLabelling L l ∧
      (∀ x y, InComponent (c.1, L) Q x y → (l x y : listedGroup (mirrorPresentation c P L)) =
        mirrorIncl h L (walkElt c P (edgeLoop Q x y))) ∧
      ∀ x y, ¬InComponent (c.1, L) Q x y → l x y = 1 := by
  classical
  have hmem : ∀ x y, InComponent (c.1, L) Q x y →
      mirrorIncl h L (walkElt c P (edgeLoop Q x y)) ∈ evenCentralizer π (mirrorVal c P L v) :=
    fun x y hxy => mem_evenCentralizer.2
      ⟨(mirrorVal_walk h (isWalk_edgeLoop hQ hxy).1).symm, hπ _⟩
  let l : ℕ → ℕ → ↥(evenCentralizer π (mirrorVal c P L v)) := fun x y =>
    if hxy : InComponent (c.1, L) Q x y then ⟨_, hmem x y hxy⟩ else 1
  refine ⟨l, fun u hu => ?_, fun x y hxy => by simp [l, hxy], fun x y hxy => by simp [l, hxy]⟩
  have hcl := (componentTest_iff.1 hQ).2.2.2
  have h01 := sameMember_getD hU hu (i := 0) (j := 1) (by omega) (by omega)
  have h12 := sameMember_getD hU hu (i := 1) (j := 2) (by omega) (by omega)
  have h02 := sameMember_getD hU hu (i := 0) (j := 2) (by omega) (by omega)
  obtain ⟨hlen, hle⟩ := hU u hu
  have hin : ∀ i, i < 3 → u.getD i 0 ∈ u := fun i hi => by
    rw [List.getD_eq_getElem _ _ (hlen ▸ hi)]
    exact List.getElem_mem _
  have hmem0 := hin 0 (by omega)
  have hmem1 := hin 1 (by omega)
  have hmem2 := hin 2 (by omega)
  generalize u.getD 0 0 = x, u.getD 1 0 = y, u.getD 2 0 = z at *
  by_cases hx : Q.getD x [] = []
  · have hy : Q.getD y [] = [] := by_contra fun hy => hcl y x h01.symm hy hx
    simp only [l]
    rw [dif_neg fun hxy => hxy.2 hx, dif_neg fun hyz => hyz.2 hy, dif_neg fun hxz => hxz.2 hx,
      one_mul]
  have hxy : InComponent (c.1, L) Q x y := ⟨h01, hx⟩
  have hyz : InComponent (c.1, L) Q y z := ⟨h12, hcl x y h01 hx⟩
  have hxz : InComponent (c.1, L) Q x z := ⟨h02, hx⟩
  simp only [l, dif_pos hxy, dif_pos hyz, dif_pos hxz]
  apply Subtype.ext
  change mirrorIncl h L _ * mirrorIncl h L _ = _
  rw [← map_mul]
  congr 1
  obtain ⟨M, hM, hsub⟩ := hL u hu
  have hstep := stepVal_mul hM (hsub hmem0) (hsub hmem1) (hsub hmem2) (hle _ hmem0) (hle _ hmem1)
    (hle _ hmem2)
  have hval : ∀ {p q : ℕ}, InComponent (c.1, L) Q p q → walkElt c P (edgeLoop Q p q) =
      toListed c P (walkVal (stepVal c) (Q.getD p [])) * toListed c P (stepVal c p q) *
        (toListed c P (walkVal (stepVal c) (Q.getD q [])))⁻¹ := by
    intro p q hpq
    have hq := hcl p q hpq.1 hpq.2
    have hwp := isWalk_of_sublist hL (isWalk_getD hQ hpq.1.1 hpq.2)
    have hwq := isWalk_of_sublist hL (isWalk_getD hQ hpq.1.2.1 hq)
    obtain ⟨m, hm, hpm, hqm⟩ := hpq.1.2.2
    obtain ⟨M', hM', hsub'⟩ := hL m hm
    obtain ⟨h₁, e₁⟩ := isWalk_concat hwp
      (show SameMember c p q from ⟨hpq.1.1, hpq.1.2.1, M', hM', hsub' hpm, hsub' hqm⟩)
    obtain ⟨h₂, e₂⟩ := isWalk_reverse hwq
    have heq : Q.getD p [] ++ [q] ++ (Q.getD q []).reverse.tail = edgeLoop Q p q := by
      rw [List.append_assoc, List.singleton_append, ← eq_cons_of_isWalk h₂, edgeLoop]
    rw [← heq, walkElt, (isWalk_append h₁ h₂).2, e₁, e₂, map_mul, map_mul, map_inv]
  rw [hval hxy, hval hyz, hval hxz, ← hstep, map_mul]
  group

variable {D D' : SignedList} {col col' : List ℕ} {e : ℤ} {Φ Ψ : D.group →* D'.group}

/-- Colours pass between maps with conjugate images of the mirrors. -/
theorem MirrorKeepsColours.of_isConj (hΨ : MirrorKeepsColours D D' col col' Ψ)
    (hconj : ∀ v, SameMember D.sideComplex v v → IsConj (Φ (D.mirror v)) (Ψ (D.mirror v))) :
    MirrorKeepsColours D D' col col' Φ := fun v w hv hw hvw =>
  hΨ v w hv hw ((hconj v hv).symm.trans hvw)

/-- **The sign passes between maps with conjugate images of the mirrors and one pairing on the
centraliser of each.** -/
theorem MirrorHasSign.of_cupPairing {a a' : ℕ} {π : D.group →* Multiplicative (ZMod 2)}
    {π' : D'.group →* Multiplicative (ZMod 2)}
    (h : treeTest D.complex a D.tree = true) (h' : treeTest D'.complex a' D'.tree = true)
    (hL : ∀ m ∈ D.sides, ∃ M ∈ D.complex.2, m ⊆ M)
    (hL' : ∀ m ∈ D'.sides, ∃ M ∈ D'.complex.2, m ⊆ M)
    (hU : ∀ u ∈ D.sides, u.length = 3 ∧ ∀ x ∈ u, x ≤ D.complex.1)
    (hπ : ∀ g, π (mirrorIncl h D.sides g) = 1) (hπ' : ∀ g, π' (mirrorIncl h' D'.sides g) = 1)
    (hπm' : ∀ w, SameMember D'.sideComplex w w → π' (D'.mirror w) = Multiplicative.ofAdd 1)
    (hsum : ∀ cc w l l', IsMemberCocycle D'.sideComplex cc →
      isWalk D'.sideComplex w w l → isWalk D'.sideComplex w w l' →
      walkElt D'.complex D'.tree l = walkElt D'.complex D'.tree l' → walkSum cc l = walkSum cc l')
    (hconj : ∀ v, SameMember D.sideComplex v v → IsConj (Φ (D.mirror v)) (Ψ (D.mirror v)))
    (hpair : ∀ v w z z₂, SameMember D.sideComplex v v → SameMember D'.sideComplex w w →
      Φ (D.mirror v) = z * D'.mirror w * z⁻¹ → Ψ (D.mirror v) = z₂ * D'.mirror w * z₂⁻¹ →
      ∀ b b₂ : ↥(evenCentralizer π (D.mirror v)) →* ↥(evenCentralizer π' (D'.mirror w)),
        (∀ g, (b g : D'.group) = z⁻¹ * Φ g * z * parityFix π' (D'.mirror w) (z⁻¹ * Φ g * z)) →
        (∀ g, (b₂ g : D'.group) =
          z₂⁻¹ * Ψ g * z₂ * parityFix π' (D'.mirror w) (z₂⁻¹ * Ψ g * z₂)) →
        ∀ l, IsLabelling D.sides l →
        ∀ f₁ f₂ : ↥(evenCentralizer π' (D'.mirror w)) →* Multiplicative ℤ,
          cupPairing D.tetra D.signs D.sides l (f₁.comp b) (f₂.comp b) =
            cupPairing D.tetra D.signs D.sides l (f₁.comp b₂) (f₂.comp b₂))
    (hΨ : MirrorHasSign D D' Ψ e) : MirrorHasSign D D' Φ e := by
  intro v Q w Q' z W c₁ c₂ hQ hQ' hz hW hc₁ hc₂
  have hv := (componentTest_iff.1 hQ).1
  have hw := (componentTest_iff.1 hQ').1
  have hm : π' (D'.mirror w) = Multiplicative.ofAdd 1 := hπm' w hw
  have hm2 : D'.mirror w * D'.mirror w = 1 := mirrorVal_sq w hw.1
  obtain ⟨z₂, hz₂⟩ : ∃ z₂, Ψ (D.mirror v) = z₂ * D'.mirror w * z₂⁻¹ := by
    obtain ⟨k, hk⟩ := isConj_iff.1 (hconj v hv)
    exact ⟨k * z, by rw [← hk, hz]; group⟩
  obtain ⟨l, hl, hlQ, hl1⟩ := exists_componentLabelling h hL hπ hQ hU
  obtain ⟨b, hb⟩ := exists_restriction π Φ hm hm2 hz
  obtain ⟨b₂, hb₂⟩ := exists_restriction π Ψ hm hm2 hz₂
  obtain ⟨f₁, hf₁⟩ := exists_walkHom h' hL' hπ' hm hw (cc := c₁) hc₁.2 (hsum c₁ w · · hc₁.2)
  obtain ⟨f₂, hf₂⟩ := exists_walkHom h' hL' hπ' hm hw (cc := c₂) hc₂.2 (hsum c₂ w · · hc₂.2)
  have hloop : ∀ x y, InComponent D.sideComplex Q x y →
      (l x y : D.group) = D.walk (edgeLoop Q x y) := fun x y hxy => (hlQ x y hxy).trans
    (listedVal_walkWord_mirror h (isWalk_of_sublist hL (isWalk_edgeLoop hQ hxy).1)).symm
  -- the restriction turns loop images into walks
  have hpull : ∀ {Θ : D.group →* D'.group} {g : D'.group} {V : ℕ → ℕ → List ℕ}
      {β : ↥(evenCentralizer π (D.mirror v)) →* ↥(evenCentralizer π' (D'.mirror w))},
      IsLoopImage D D' Θ Q w g V →
      (∀ u, (β u : D'.group) = g⁻¹ * Θ u * g * parityFix π' (D'.mirror w) (g⁻¹ * Θ u * g)) →
      ∀ {cc : ℕ → ℕ → ℤ} {f : ↥(evenCentralizer π' (D'.mirror w)) →* Multiplicative ℤ},
      (∀ (u : ↥(evenCentralizer π' (D'.mirror w))) k, isWalk D'.sideComplex w w k →
        (u : D'.group) = mirrorIncl h' D'.sides (walkElt D'.complex D'.tree k) →
        (f u).toAdd = walkSum cc k) →
      pullback D.sideComplex Q cc V = fun x y => ((f.comp β) (l x y)).toAdd := by
    intro Θ g V β hV hβ cc f hf
    funext x y
    unfold pullback
    split
    · rename_i hxy
      obtain ⟨hwalk, hcase⟩ := hV x y hxy
      refine (hf _ _ hwalk ?_).symm
      have hwv : D'.walk (V x y) = mirrorIncl h' D'.sides (walkElt D'.complex D'.tree (V x y)) :=
        listedVal_walkWord_mirror h' (isWalk_of_sublist hL' hwalk)
      rw [hβ, hloop x y hxy]
      rcases hcase with he | he <;> rw [he, hwv]
      · have e' : g⁻¹ * (g * mirrorIncl h' D'.sides (walkElt D'.complex D'.tree (V x y)) * g⁻¹) *
            g =
            mirrorIncl h' D'.sides (walkElt D'.complex D'.tree (V x y)) := by group
        rw [e', parityFix, if_pos (hπ' _), mul_one]
      · have e' : g⁻¹ * (g * (mirrorIncl h' D'.sides (walkElt D'.complex D'.tree (V x y)) *
              D'.mirror w) * g⁻¹) * g =
            mirrorIncl h' D'.sides (walkElt D'.complex D'.tree (V x y)) * D'.mirror w := by group
        rw [e', parityFix, if_neg (by rw [map_mul, hπ', hm, one_mul]; decide), mul_assoc, hm2,
          mul_one]
    · rename_i hxy
      simp [hl1 x y hxy]
  have hex : ∀ x y, InComponent D.sideComplex Q x y → ∃ k, isWalk D'.sideComplex w w k ∧
      (Ψ (D.walk (edgeLoop Q x y)) = z₂ * D'.walk k * z₂⁻¹ ∨
        Ψ (D.walk (edgeLoop Q x y)) = z₂ * (D'.walk k * D'.mirror w) * z₂⁻¹) := by
    intro x y hxy
    rw [← hloop x y hxy]
    have hu : Commute (z₂⁻¹ * Ψ (l x y) * z₂) (D'.mirror w) := by
      have he := congrArg Ψ (mem_evenCentralizer.1 (l x y).2).1
      rw [map_mul, map_mul, hz₂] at he
      rw [commute_iff_eq]
      calc z₂⁻¹ * Ψ (l x y) * z₂ * D'.mirror w
          = z₂⁻¹ * (Ψ (l x y) * (z₂ * D'.mirror w * z₂⁻¹)) * z₂ := by group
        _ = D'.mirror w * (z₂⁻¹ * Ψ (l x y) * z₂) := by rw [he]; group
    obtain ⟨k, hk, hk'⟩ := exists_walk_of_commute_mirrorVal h' hL' hw hu
    have hwv : D'.walk k = mirrorIncl h' D'.sides (walkElt D'.complex D'.tree k) :=
      listedVal_walkWord_mirror h' (isWalk_of_sublist hL' hk)
    refine ⟨k, hk, hk'.imp (fun he => ?_) fun he => ?_⟩ <;> rw [hwv, ← he] <;> group
  choose! W₂ hW₂ using hex
  have hs := hΨ v Q w Q' z₂ W₂ c₁ c₂ hQ hQ' hz₂ hW₂ hc₁ hc₂
  rw [SignedList.chainPairing, hpull hW hb hf₁, hpull hW hb hf₂, ← cupPairing_eq_pairing]
  rw [SignedList.chainPairing, hpull hW₂ hb₂ hf₁, hpull hW₂ hb₂ hf₂, ← cupPairing_eq_pairing] at hs
  rw [hpair v w z z₂ hv hw hz hz₂ b b₂ hb hb₂ l hl f₁ f₂, hs]

end LowDimensionalTopology.ListedGroup
