import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.CellularMap

/-!
# Squares seen in a subquotient

A non-zero second Steenrod square on the realisation of a subfunctor of a quotient functor is one
of the functor itself, if every cocycle of the subfunctor extends to the quotient and the part
taken away lies below the degree in which the square is read.
-/

noncomputable section

open scoped Classical

namespace Canon.LinkHomology.RealizationCohomology

open Canon.ModTwoCochain

variable {n k : ℕ} {F : BurnsideCubeFunctor n} {B : ∀ v, Set (F.obj v)} (hB : F.IsStable B)

/-- A quotient functor has the span elements of the functor between the elements left. -/
theorem card_span_quot {u v : CubeVertex n} (h : v < u)
    (x : (BurnsideCubeFunctor.quot hB).obj u) (y : (BurnsideCubeFunctor.quot hB).obj v) :
    Nat.card {a : (BurnsideCubeFunctor.quot hB).hom u v h //
        (BurnsideCubeFunctor.quot hB).src a = x ∧ (BurnsideCubeFunctor.quot hB).tgt a = y} =
      Nat.card {a : F.hom u v h // F.src a = x.1 ∧ F.tgt a = y.1} :=
  Nat.card_congr
    { toFun := fun a => ⟨a.1.1, congrArg Subtype.val a.2.1, congrArg Subtype.val a.2.2⟩
      invFun := fun a => ⟨⟨a.1, a.2.2.symm ▸ y.2⟩, Subtype.ext a.2.1, Subtype.ext a.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A subfunctor has the span elements of the functor between its elements. -/
theorem card_span_sub {u v : CubeVertex n} (h : v < u)
    (x : (BurnsideCubeFunctor.sub hB).obj u) (y : (BurnsideCubeFunctor.sub hB).obj v) :
    Nat.card {a : (BurnsideCubeFunctor.sub hB).hom u v h //
        (BurnsideCubeFunctor.sub hB).src a = x ∧ (BurnsideCubeFunctor.sub hB).tgt a = y} =
      Nat.card {a : F.hom u v h // F.src a = x.1 ∧ F.tgt a = y.1} :=
  Nat.card_congr
    { toFun := fun a => ⟨a.1.1, congrArg Subtype.val a.2.1, congrArg Subtype.val a.2.2⟩
      invFun := fun a => ⟨⟨a.1, a.2.1.symm ▸ x.2⟩, Subtype.ext a.2.1, Subtype.ext a.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The generators of a quotient functor among those of the functor. -/
def quotLift (q : ℕ) :
    (VertexIndex (BurnsideCubeFunctor.quot hB) k q →₀ ℤ) →+ (VertexIndex F k q →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom fun z => ⟨⟨z.1.1, z.1.2.1⟩, z.2⟩

/-- Lifting and projecting gives back the chain. -/
theorem proj_quotLift (r : SpatialRefinement F k) {q : ℕ}
    (s : VertexIndex (BurnsideCubeFunctor.quot hB) k q →₀ ℤ) :
    (CellularMap.proj hB r).vertexImage q (quotLift hB q s) = s := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single z t =>
    show (CellularMap.proj hB r).vertexImage q (Finsupp.mapDomain _ (Finsupp.single z t)) = _
    rw [Finsupp.mapDomain_single, CellularMap.vertexImage, ElementComplex.ofValues_single]
    obtain ⟨⟨v, x, hx⟩, hz⟩ := z
    show t • (if h : x ∈ B v then none else some (⟨x, h⟩ : {y // y ∉ B v})).elim
      (0 : VertexIndex (BurnsideCubeFunctor.quot hB) k q →₀ ℤ) _ = _
    rw [dif_neg hx]
    exact Finsupp.smul_single_one _ t

/-- Above the part taken away, projecting and lifting gives back the chain. -/
theorem quotLift_proj (r : SpatialRefinement F k) {q : ℕ}
    (hq : ∀ v x, x ∈ B v → (vertexState v).card + k ≠ q) (s : VertexIndex F k q →₀ ℤ) :
    quotLift hB q ((CellularMap.proj hB r).vertexImage q s) = s := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single z t =>
    obtain ⟨⟨v, x⟩, hz⟩ := z
    have hx : x ∉ B v := fun h => hq v x h hz
    rw [CellularMap.vertexImage, ElementComplex.ofValues_single]
    show quotLift hB q (t • (if h : x ∈ B v then none else some (⟨x, h⟩ : {y // y ∉ B v})).elim
      (0 : VertexIndex (BurnsideCubeFunctor.quot hB) k q →₀ ℤ) _) = _
    rw [dif_neg hx]
    show quotLift hB q (t • Finsupp.single (⟨⟨v, ⟨x, hx⟩⟩, hz⟩ :
      VertexIndex (BurnsideCubeFunctor.quot hB) k q) 1) = _
    rw [map_zsmul]
    show t • Finsupp.mapDomain _ (Finsupp.single _ 1) = _
    rw [Finsupp.mapDomain_single]
    exact Finsupp.smul_single_one _ t

/-- A non-zero square of a subfunctor of a quotient is one of the functor, if the cocycles of the
subfunctor extend to the quotient and what is taken away lies in degrees of at most the lower one.
-/
theorem hasSquare_of_subquotient {S : ∀ v, Set ((BurnsideCubeFunctor.quot hB).obj v)}
    (hS : (BurnsideCubeFunctor.quot hB).IsStable S) (hk : 0 < k) (r : SpatialRefinement F k)
    {m : ℕ} (hlow : ∀ v x, x ∈ B v → (vertexState v).card + k ≤ m)
    (hext : ∀ c' : CellCochain (BurnsideCubeFunctor.sub hS) k m, IsCellCocycle c' →
      ∃ c : CellCochain (BurnsideCubeFunctor.quot hB) k m, IsCellCocycle c ∧
        c.comp ((CellularMap.incl hS (r.quot hB)).vertexImage m) = c')
    (h : HasSquare ({{base ((r.quot hB).sub hS)}} :
      Set (Set ((r.quot hB).sub hS).Realization)) m) :
    HasSquare ({{base r}} : Set (Set r.Realization)) m := by
  obtain ⟨c', z', hc', hz', hval⟩ := exists_squareValue_eq_one _ hk h
  obtain ⟨c, hc, rfl⟩ := hext c' hc'
  let ι := CellularMap.incl hS (r.quot hB)
  let π := CellularMap.proj hB r
  set z := ι.vertexImage (m + 2) z' with hzdef
  have hz : IsModTwoCycle z := ι.isModTwoCycle_vertexImage hz'
  have hlift : IsModTwoCycle (quotLift hB (m + 2) z) := fun a => by
    have e : vertexBoundary F k (m + 1) (quotLift hB (m + 2) z) =
        quotLift hB (m + 1) (vertexBoundary _ k (m + 1) z) := by
      conv_rhs => rw [← proj_quotLift hB r z]
      rw [CellularMap.vertexBoundary_vertexImage,
        quotLift_proj hB r fun v x hx => by have := hlow v x hx; omega]
    rw [e]
    exact hz (a.comp (quotLift hB (m + 1)))
  refine hasSquare_of_squareValue r hk (π.isCellCocycle_comp hc) hlift ?_
  rw [π.squareValue_comp hk hc hlift, proj_quotLift, hzdef, ← ι.squareValue_comp hk hc hz']
  exact hval

/-- A cochain is a cocycle as soon as it vanishes on the boundary of each element. -/
theorem isCellCocycle_iff {q : ℕ} {c : CellCochain F k q} :
    IsCellCocycle c ↔ ∀ z : VertexIndex F k (q + 1),
      c (vertexBoundary F k q (Finsupp.single z 1)) = 0 := by
  refine ⟨fun h z => DFunLike.congr_fun h _, fun h => Finsupp.addHom_ext fun z t => ?_⟩
  rw [AddMonoidHom.comp_apply, ← Finsupp.smul_single_one z t, map_zsmul, map_zsmul, h, smul_zero]
  rfl

/-- The value of a cochain on the boundary of an element: the sum over the edges down from it. -/
theorem apply_vertexBoundary_single {q : ℕ} (c : CellCochain F k q)
    (z : VertexIndex F k (q + 1)) :
    c (vertexBoundary F k q (Finsupp.single z 1)) =
      ∑ i : {i // i ∈ vertexState z.1.1},
        (edgeImage (clearBit_lt i.2) z.1.2).sum fun y t =>
          (t : ZMod 2) * c (Finsupp.single ⟨⟨clearBit z.1.1 i, y⟩, card_clearBit_add z.2 i⟩ 1) := by
  rw [vertexBoundary, ElementComplex.ofValues_single, one_smul, vertexBoundaryValue, map_neg,
    map_sum, CharTwo.neg_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, Finsupp.mapDomain, map_finsuppSum]
  have hsign : ∀ a : ZMod 2, edgeSign z.1.1 i • a = a := fun a => by
    rcases neg_one_pow_eq_or ℤ ((vertexState z.1.1).filter fun b => i.1 < b).card with h | h <;>
      simp [edgeSign, h, CharTwo.neg_eq]
  rw [hsign]
  refine Finsupp.sum_congr fun y _ => ?_
  rw [← Finsupp.smul_single_one _ (edgeImage _ z.1.2 y), map_zsmul, zsmul_eq_mul]

/-- Modulo two, the value of a cochain on the boundary of an element counts the span elements
along the edges down from it. -/
theorem apply_vertexBoundary_eq_sum {q : ℕ} [Fintype (VertexIndex F k q)] (c : CellCochain F k q)
    (z : VertexIndex F k (q + 1)) :
    c (vertexBoundary F k q (Finsupp.single z 1)) =
      ∑ z' : VertexIndex F k q, (if h : z'.1.1 < z.1.1 then
        (Nat.card {a : F.hom _ _ h // F.src a = z.1.2 ∧ F.tgt a = z'.1.2} : ZMod 2) else 0) *
          c (Finsupp.single z' 1) := by
  have := fun v : CubeVertex n => Fintype.ofFinite (F.obj v)
  rw [apply_vertexBoundary_single,
    Finset.sum_congr rfl fun i _ => Finsupp.sum_fintype _ _ (fun y => by simp),
    Finset.sum_sigma']
  refine Finset.sum_of_injOn
    (fun p => (⟨⟨clearBit z.1.1 p.1, p.2⟩, card_clearBit_add z.2 p.1⟩ : VertexIndex F k q))
    ?_ (by simp) ?_ fun p _ => ?_
  · rintro ⟨i, y⟩ - ⟨i', y'⟩ - e
    obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 (congrArg Subtype.val e)
    obtain rfl : i = i' := Subtype.ext ((Finset.erase_inj _ i.2).1
      (by simpa [vertexState_clearBit] using congrArg vertexState e₁))
    obtain rfl : y = y' := eq_of_heq e₂
    rfl
  · rintro ⟨⟨v, y⟩, hv⟩ - hout
    rw [dif_neg, zero_mul]
    intro hlt
    obtain ⟨i, hi, hi'⟩ := Finset.exists_of_ssubset (vertexState_ssubset hlt)
    have hv' : (vertexState v) = (vertexState z.1.1).erase i :=
      Finset.eq_of_subset_of_card_le
        (fun a ha => Finset.mem_erase.2 ⟨fun e => hi' (e ▸ ha), (vertexState_ssubset hlt).1 ha⟩)
        (by
          rw [Finset.card_erase_of_mem hi]
          have := z.2
          change (vertexState v).card + k = q at hv
          omega)
    obtain rfl : v = clearBit z.1.1 i :=
      vertexState_injective (by rw [hv', vertexState_clearBit])
    exact hout ⟨⟨⟨i, hi⟩, y⟩, by simp, rfl⟩
  · rw [dif_pos (clearBit_lt p.1.2), edgeImage_apply, Int.cast_natCast]

end Canon.LinkHomology.RealizationCohomology

end
