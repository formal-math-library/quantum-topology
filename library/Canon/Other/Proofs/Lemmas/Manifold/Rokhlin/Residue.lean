import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Defs
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.DeterminantInvariance
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TransportedKnot
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.Manifold
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Every characteristic sublink has a Rokhlin residue

Meridians of some of the components, framed by membership in a characteristic sublink, make the
determinant of the linking matrix odd: modulo two the images of the matrix and the unit vectors
of these components are to span everything, and the fewest such components do. Every link is
Kirby equivalent to one with even framings, and the parity of the determinant is a property of
the Kirby class.

## Main results

* `Canon.SpatialFramedLink.IsExtension.linkingMatrix_eq`
* `Canon.SpatialFramedLink.exists_hasRokhlinResidue`
-/

noncomputable section

open Finset Function Matrix
open scoped ContDiff

namespace Canon

/-- For a symmetric matrix modulo two there are coordinates whose unit vectors complement its
image, so that no kernel vector but zero vanishes on all of them. -/
theorem exists_complement_coordinates {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n (ZMod 2)} (hA : A.IsSymm) :
    ∃ S : Finset n, ∀ x u : n → ZMod 2, (∀ i ∉ S, u i = 0) → A *ᵥ x + u = 0 →
      u = 0 ∧ ((∀ i ∈ S, x i = 0) → x = 0) := by
  classical
  let spans := fun S : Finset n =>
    ∀ v, ∃ x u : n → ZMod 2, (∀ i ∉ S, u i = 0) ∧ A *ᵥ x + u = v
  obtain ⟨S, hS, hmin⟩ := (univ.powerset.filter spans).exists_min_image Finset.card
    ⟨univ, mem_filter.2 ⟨mem_powerset.2 le_rfl,
      fun v => ⟨0, v, fun i hi => absurd (mem_univ i) hi, by simp⟩⟩⟩
  have hS' : spans S := (mem_filter.1 hS).2
  refine ⟨S, fun x u hu h => ?_⟩
  have hu0 : u = 0 := by
    by_contra hne
    obtain ⟨i, hi⟩ := ne_iff.1 hne
    rw [Pi.zero_apply] at hi
    have hiS : i ∈ S := by_contra fun hiS => hi (hu i hiS)
    have hi1 : u i = 1 := ((by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) (u i)).resolve_left hi
    refine (card_erase_lt_of_mem hiS).not_ge (hmin _ (mem_filter.2 ⟨by simp, fun v => ?_⟩))
    obtain ⟨x', u', hu', hv⟩ := hS' v
    refine ⟨x' + u' i • x, u' + u' i • u, fun j hj => ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji
        simp [hi1, CharTwo.add_self_eq_zero]
      · have : j ∉ S := fun h => hj (mem_erase.2 ⟨hji, h⟩)
        simp [hu j this, hu' j this]
    · rw [mulVec_add, mulVec_smul, add_add_add_comm, hv, ← smul_add, h, smul_zero, add_zero]
  refine ⟨hu0, fun hx => funext fun i => ?_⟩
  rw [hu0, add_zero] at h
  obtain ⟨x', u', hu', hv⟩ := hS' (Pi.single i 1)
  have h₁ : x ⬝ᵥ (A *ᵥ x') = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, h, zero_dotProduct]
  have h₂ : x ⬝ᵥ u' = 0 := Finset.sum_eq_zero fun j _ => by
    by_cases hj : j ∈ S
    · rw [hx j hj, zero_mul]
    · rw [hu' j hj, mul_zero]
  rw [← mul_one (x i), ← dotProduct_single, ← hv, dotProduct_add, h₁, h₂, add_zero, Pi.zero_apply]

/-- A matrix of odd determinant has only one characteristic set. -/
theorem IsCharacteristicSet.eq_of_odd_det {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℤ} (hA : Odd A.det) {C C' : Finset n} (h : IsCharacteristicSet A C)
    (h' : IsCharacteristicSet A C') : C = C' := by
  have hdet : (A.map (Int.cast : ℤ → ZMod 2)).det ≠ 0 := by
    rw [show (Int.cast : ℤ → ZMod 2) = Int.castRingHom (ZMod 2) from rfl,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h0 => Int.not_even_iff_odd.2 hA
      (even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h0))
  have hx : ((fun i => if i ∈ C then 1 else 0) - fun i => if i ∈ C' then 1 else 0 : n → ZMod 2) =
      0 := by
    by_contra hne
    refine hdet (exists_mulVec_eq_zero_iff.1 ⟨_, hne, funext fun i => ?_⟩)
    simp [mulVec, dotProduct, mul_sub, h i, h' i]
  exact Finset.ext fun i => by
    have := congrFun hx i
    simp only [Pi.sub_apply, Pi.zero_apply] at this
    split_ifs at this with h₁ h₂ h₂ <;> simp_all

namespace SpatialFramedLink

variable {F G : SpatialFramedLink}

/-- An extension has the linking matrix of the link on its components. -/
theorem IsExtension.linkingMatrix_eq {e : Fin F.numComponents ↪ Fin G.numComponents}
    (he : F.IsExtension G e) (i j : Fin F.numComponents) :
    G.linkingMatrix (e i) (e j) = F.linkingMatrix i j := by
  by_cases hij : i = j
  · subst hij
    simp only [linkingMatrix, dite_true]
    refine G.framingNumber_eq_of_hasPushOffLinking (e i) ?_
    rw [(he i).1, (he i).2]
    exact F.hasPushOffLinking_framingNumber i
  · simp only [linkingMatrix, dif_neg hij, dif_neg (e.injective.ne hij)]
    exact congrArg₂ (fun γ δ => round (gaussLinkingIntegral γ δ)) (he i).1 (he j).1

/-- Meridians of chosen components with chosen framing numbers extend a link. -/
theorem exists_extension_meridians (F : SpatialFramedLink) {m : ℕ}
    (f : Fin m ↪ Fin F.numComponents) (p : Fin m → ℤ) :
    ∃ (G : SpatialFramedLink) (π : Fin F.numComponents ⊕ Fin m ≃ Fin G.numComponents),
      F.IsExtension G (Embedding.inl.trans π.toEmbedding) ∧
      (∀ i k, (G.linkingMatrix (π (.inl i)) (π (.inr k)) : ZMod 2) = if i = f k then 1 else 0) ∧
      ∀ k, G.linkingMatrix (π (.inr k)) (π (.inr k)) = p k := by
  obtain ⟨τ, hτ⟩ := F.exists_hasTubeFramings
  choose K c hK using fun k => hτ.1.exists_meridianKnot (f k)
  let curve : Fin (F.numComponents + m) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    Fin.append F.curve fun k u => τ (f k) (0, unitPoint u)
  have hmiss : ∀ i k s t, F.curve i t ≠ τ (f k) (0, unitPoint s) := fun i k s t e =>
    (hτ.1.areDisjointLoops_tubeMeridian (f k) i).apply_ne s t e.symm
  let L : Link :=
    { numComponents := F.numComponents + m
      curve := curve
      smooth := fun a => by
        cases a using Fin.addCases with
        | left i => simpa [curve] using F.smooth i
        | right k => simpa [curve, hK k] using (K k).smooth (c k)
      periodic := fun a => by
        cases a using Fin.addCases with
        | left i => simpa [curve] using F.periodic i
        | right k => simpa [curve, hK k] using (K k).periodic (c k)
      deriv_ne_zero := fun a t => by
        cases a using Fin.addCases with
        | left i => simpa [curve] using F.deriv_ne_zero i t
        | right k => simpa [curve, hK k] using (K k).deriv_ne_zero (c k) t
      eq_imp := fun a b s t e => by
        cases a using Fin.addCases with
        | left i =>
          cases b using Fin.addCases with
          | left j =>
            obtain ⟨rfl, h⟩ := F.eq_imp i j s t (by simpa [curve] using e)
            exact ⟨rfl, h⟩
          | right l => exact absurd (by simpa [curve] using e) (hmiss i l t s)
        | right k =>
          cases b using Fin.addCases with
          | left j => exact absurd (by simpa [curve] using e.symm) (hmiss j k s t)
          | right l =>
            simp only [curve, Fin.append_right] at e
            obtain rfl := f.injective (hτ.1.eq_imp _ _ _ _ e).1
            exact ⟨rfl, ((K k).eq_imp (c k) (c k) s t (by rw [hK k]; exact e)).2⟩ }
  obtain ⟨v, hv, hn⟩ := exists_framingNumber_eq_apply L (Fin.append (fun _ => 0) p)
  let G : SpatialFramedLink :=
    { toLink := L
      framing := Fin.append F.framing fun k => v (Fin.natAdd F.numComponents k)
      isFraming := fun a => by
        cases a using Fin.addCases with
        | left i => simpa [L, curve] using F.isFraming i
        | right k => simpa using hv (Fin.natAdd F.numComponents k) }
  refine ⟨G, finSumFinEquiv, fun i => ⟨?_, ?_⟩, fun i k => ?_, fun k => ?_⟩
  · exact Fin.append_left F.curve (fun k u => τ (f k) (0, unitPoint u)) i
  · exact Fin.append_left F.framing (fun k => v (Fin.natAdd F.numComponents k)) i
  · have h : Fin.castAdd m i ≠ Fin.natAdd F.numComponents k := fun e => by
      have := congrArg Fin.val e
      simp at this
      omega
    have hd := hτ.1.areDisjointLoops_tubeMeridian (f k) i
    rw [← hτ.1.intCast_linkingNumber_tubeMeridian (f k) i, ← linkingNumber_comm hd,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    refine congrArg Int.cast ((dif_neg h).trans ?_)
    refine congrArg₂ (fun γ δ => round (gaussLinkingIntegral γ δ)) ?_ ?_ <;> simp [G, L, curve]
  · rw [finSumFinEquiv_apply_right]
    refine (dif_pos rfl).trans ?_
    refine (G.framingNumber_eq_of_hasPushOffLinking _ (k := p k) ?_)
    have := hasPushOffLinking_framingNumber ⟨L, v, hv⟩ (Fin.natAdd F.numComponents k)
    rw [hn, Fin.append_right] at this
    simpa [G] using this

/-- Surgery on an unknot framed `±1` keeps the Kirby class. -/
theorem IsUnknotSurgery.isKirbyEquivalent {A B : SpatialFramedLink} (h : A.IsUnknotSurgery B) :
    A.IsKirbyEquivalent B := by
  obtain ⟨X, hX⟩ := A.exists_isSurgeryPresentation
  obtain ⟨Y, hY⟩ := B.exists_isSurgeryPresentation
  exact (hX.areOrientedHomeomorphic_iff_isKirbyEquivalent hY).1
    (IsFennRourkeMove.areOrientedHomeomorphic (Or.inl h) hX hY)

/-- Every framed link is Kirby equivalent to one with even framings. -/
theorem exists_isKirbyEquivalent_even (G : SpatialFramedLink) :
    ∃ E : SpatialFramedLink, G.IsKirbyEquivalent E ∧ ∀ i, Even (E.framingNumber i) := by
  obtain ⟨E, hGE, hE⟩ := exists_related_even_framings (R := IsKirbyEquivalent)
    (fun h h' => Relation.EqvGen.trans _ _ _ h h')
    (fun h => Relation.EqvGen.rel _ _ (.inl h))
    (fun h => ⟨h.isKirbyEquivalent, Relation.EqvGen.symm _ _ h.isKirbyEquivalent⟩)
    (fun {A B} h => Relation.EqvGen.rel _ _ (.inr (.inr (.inr
      ⟨A, B, isIsotopicUnoriented_refl A, h, isIsotopicUnoriented_refl B⟩))))
  exact ⟨E, hGE, fun i => by simpa [linkingMatrix] using hE i⟩

/-- A link is extended by components that keep a sublink characteristic and make the determinant
odd. -/
theorem exists_extension_odd_det {C : Finset (Fin F.numComponents)}
    (hC : IsCharacteristicSet F.linkingMatrix C) :
    ∃ (G : SpatialFramedLink) (e : Fin F.numComponents ↪ Fin G.numComponents),
      F.IsExtension G e ∧ IsCharacteristicSet G.linkingMatrix (C.map e) ∧
        Odd G.linkingMatrix.det := by
  classical
  obtain ⟨S, hS⟩ := exists_complement_coordinates
    (A := F.linkingMatrix.map (Int.cast : ℤ → ZMod 2)) (F.isSymm_linkingMatrix.map _)
  let f : Fin S.card ↪ Fin F.numComponents := (S.orderEmbOfFin rfl).toEmbedding
  obtain ⟨G, π, he, hlk, hp⟩ :=
    F.exists_extension_meridians f fun k => if f k ∈ C then 1 else 0
  have hll : ∀ i j, G.linkingMatrix (π (.inl i)) (π (.inl j)) = F.linkingMatrix i j :=
    fun i j => he.linkingMatrix_eq i j
  have hrl : ∀ k i, (G.linkingMatrix (π (.inr k)) (π (.inl i)) : ZMod 2) =
      if i = f k then 1 else 0 := fun k i => by
    rw [G.isSymm_linkingMatrix.apply]; exact hlk i k
  refine ⟨G, _, he, fun a => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := π.surjective a
    rw [Finset.sum_map]
    simp only [Embedding.trans_apply, Embedding.inl_apply, Equiv.coe_toEmbedding]
    rcases x with i | k
    · simp only [hll]
      exact hC i
    · simp only [hrl, hp, Finset.sum_ite_eq']
      split_ifs <;> simp
  · suffices h : (G.linkingMatrix.map (Int.cast : ℤ → ZMod 2)).det ≠ 0 by
      rw [← Int.not_even_iff_odd]
      intro hev
      apply h
      rw [show (Int.cast : ℤ → ZMod 2) = Int.castRingHom (ZMod 2) from rfl,
        ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hev.two_dvd
    intro hdet
    obtain ⟨z, hz0, hz⟩ := exists_mulVec_eq_zero_iff.2 hdet
    let x : Fin F.numComponents → ZMod 2 := fun i => z (π (.inl i))
    let u : Fin F.numComponents → ZMod 2 := fun i =>
      ∑ k, if i = f k then z (π (.inr k)) else 0
    have row : ∀ y, ∑ i, (G.linkingMatrix (π y) (π (.inl i)) : ZMod 2) * x i +
        ∑ k, (G.linkingMatrix (π y) (π (.inr k)) : ZMod 2) * z (π (.inr k)) = 0 := fun y => by
      have := congrFun hz (π y)
      simp only [mulVec, dotProduct, ← π.sum_comp, Fintype.sum_sum_type, map_apply,
        Pi.zero_apply] at this
      exact this
    have hu : ∀ i ∉ S, u i = 0 := fun i hi => Finset.sum_eq_zero fun k _ =>
      if_neg fun (e : i = f k) => hi (e ▸ S.orderEmbOfFin_mem rfl k)
    obtain ⟨hu0, hx⟩ := hS x u hu (funext fun i => by
      simpa [u, hll, hlk, mulVec, dotProduct] using row (.inl i))
    have hy : ∀ k, z (π (.inr k)) = 0 := fun k => by
      simpa [u, f.injective.eq_iff] using congrFun hu0 (f k)
    refine hz0 (funext fun a => ?_)
    obtain ⟨y, rfl⟩ := π.surjective a
    rcases y with i | k
    · refine congrFun (hx fun j hj => ?_) i
      obtain ⟨k, rfl⟩ : ∃ k, f k = j := by
        have : j ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hj
        exact this
      simpa [hrl, hy] using row (.inr k)
    · exact hy k

/-- A sublink that is characteristic in an extension is characteristic in the link. -/
theorem IsExtension.isCharacteristicSet_of_map {e : Fin F.numComponents ↪ Fin G.numComponents}
    (he : F.IsExtension G e) {C : Finset (Fin F.numComponents)}
    (hC : IsCharacteristicSet G.linkingMatrix (C.map e)) :
    IsCharacteristicSet F.linkingMatrix C := fun i => by
  have := hC (e i)
  simpa only [Finset.sum_map, he.linkingMatrix_eq] using this

/-- Only characteristic sublinks have residues. -/
theorem HasRokhlinResidue.isCharacteristicSet {C : Finset (Fin F.numComponents)} {m : ZMod 16}
    (h : F.HasRokhlinResidue C m) : IsCharacteristicSet F.linkingMatrix C := by
  obtain ⟨G, E, e, he, hCG, -⟩ := h
  exact he.isCharacteristicSet_of_map hCG

/-- Whether the determinant is odd is a property of the Kirby class. -/
theorem IsKirbyEquivalent.odd_det {E : SpatialFramedLink} (h : G.IsKirbyEquivalent E)
    (hG : Odd G.linkingMatrix.det) : Odd E.linkingMatrix.det := by
  rwa [← Int.natAbs_odd, ← h.natAbs_det_eq, Int.natAbs_odd]

/-- Every characteristic sublink has a residue. -/
theorem exists_hasRokhlinResidue {C : Finset (Fin F.numComponents)}
    (hC : IsCharacteristicSet F.linkingMatrix C) : ∃ m, F.HasRokhlinResidue C m := by
  obtain ⟨G, e, he, hCG, hdet⟩ := exists_extension_odd_det hC
  obtain ⟨E, hGE, hE⟩ := G.exists_isKirbyEquivalent_even
  exact ⟨_, G, E, e, he, hCG, hdet, hE, hGE, rfl⟩

end SpatialFramedLink

end Canon

end
