import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerCrystals
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CutTransport
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ProductArrow

/-!
# Values of equivariant crystals

The values of a crystal on the affine Grassmannian that is equivariant against a character of the
group `J` of loops, at the loops of an orbit of `J`, are its value at one loop times the exponential
of the character.

## Main results

* `SatakeTheory.MainEquivalence.IsEquivariantCrystal.pullbackClass_eq`: values at a loop and at its
  product with a root point.
* `SatakeTheory.MainEquivalence.IsEquivariantCrystal.nonempty_orbitPoint_iso`: values on the orbit of
  `t ^ ν`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry LanglandsSpectral
  HopfAlgebra LanglandsTheory SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap ofFunctor ofFunctorMap fiberProductFst
  fiberProductSnd prodLift)
open DerivedGeometry.Prestack (pullbackClass)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

section Families

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι : Type u} {X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) {A : CommAlgCat.{u} k}

/-- Root points are natural in the algebra. -/
theorem loops_x {A B : CommAlgCat.{u} k} (f : A ⟶ B) (i : ι) (n : ℤ) (a : A) :
    (DiscChange.ofUnit f 1).loops H (D.x i (HahnSeries.single n a)) =
      D.x i (HahnSeries.single n (f.hom a)) := by
  rw [DiscChange.loops_ofUnit_one]
  refine (D.map_x _ i _).trans (congrArg (D.x i) ?_)
  exact HahnSeries.map_single (ZeroHomClass.toZeroHom f.hom)

/-- Loops that differ by arcs are isomorphic points of the affine Grassmannian, also after
translation by a root point. -/
theorem nonempty_translate_hom (i : ι) (n : ℤ) (a : A) (g g' : LoopGroup k H A)
    (h : g'⁻¹ * (D.x i (HahnSeries.single n a) * g) ∈ (ArcGroup.toLoopGroup k H A).range) :
    Nonempty ((prodLift (functionMap a) (LoopFamily.ofLoop g).point).comp
      ((rootLine D i n).translate 1) ⟶ (LoopFamily.ofLoop g').point) := by
  obtain ⟨c, hc⟩ := h
  have key {R : CommAlgCat.{u} k} (f : A ⟶ R) : ArcGroup.toLoopGroup k H R
      ((DiscChange.ofUnit f 1).arcs H c) = ((DiscChange.ofUnit f 1).loops H g')⁻¹ *
        (DiscChange.ofUnit (𝟙 R) 1).loops H (D.x i (HahnSeries.single n (f.hom a)) *
          (DiscChange.ofUnit (𝟙 R) 1).loops H ((DiscChange.ofUnit f 1).loops H g)) := by
    rw [DiscChange.ofUnit_id_one, DiscChange.loops_id, DiscChange.loops_id,
      ← DiscChange.loops_toLoopGroup, hc, map_mul, map_mul, map_inv, loops_x]
  exact ⟨BasedNatTrans.mk ⟨fun z => (⟨𝟙 z.1, fun j => ⟨_, key z.2⟩⟩ : FramedChain.Hom (k := k)
    (H := H) ⟨z.1, fun _ => D.x i (HahnSeries.single n (z.2.hom a)) *
      (DiscChange.ofUnit (𝟙 z.1) 1).loops H ((DiscChange.ofUnit z.2 1).loops H g)⟩
      ⟨z.1, fun _ => (DiscChange.ofUnit z.2 1).loops H g'⟩), fun z z' f => FramedChain.Hom.ext
        ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)⟩ fun z =>
          IsHomLift.of_fac' (framedChains k H 1).p _ _ rfl rfl
            ((Category.id_comp _).trans (Category.id_comp _)).symm⟩

/-- The constant family of a loop over the ground field. -/
theorem point_constantLoop (g : LoopGroup k H k) :
    (LoopFamily.ofLoop (constantLoop k H A g)).point =
      (ClassicalPrestack.toFinal _).comp (LoopFamily.ofGround g).point := by
  have key {R : CommAlgCat.{u} k} (f : A ⟶ R) :
      (DiscChange.ofUnit f 1).loops H (constantLoop k H A g) =
        (DiscChange.ofUnit (CommAlgCat.ofHom (Algebra.ofId k R)) 1).loops H g := by
    rw [DiscChange.loops_ofUnit_one, DiscChange.loops_ofUnit_one]
    exact map_constantLoop k H f g
  have h : LoopFamily.ofLoop (constantLoop k H A g) =
      (⟨fun z => (LoopFamily.ofGround g).loop z.1,
        fun f => (LoopFamily.ofGround g).loops_loop f.1⟩ :
          LoopFamily H (ofFunctor (coyoneda.obj (op A)))) := by
    unfold LoopFamily.ofLoop
    congr
    exact funext fun z => key z.2
  rw [h]
  rfl

end Families

section Classes

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {b : D.P.Base}
  {m : ι → ℤ} {e : sheafColours (affineLine k).deRham}
  {W : sheafColours (framedChains k H 1).deRham} {A : CommAlgCat.{u} k}

/-- **The values of an equivariant crystal** at a loop and at its product with a root point. -/
theorem IsEquivariantCrystal.pullbackClass_eq (hW : IsEquivariantCrystal D b m e W) {i : ι} {n : ℤ}
    (hn : 0 < n + m i ∨ 0 = n + m i ∧ b.IsPos i) {a : A} {g g' : LoopGroup k H A}
    (h : g'⁻¹ * (D.x i (HahnSeries.single n a) * g) ∈ (ArcGroup.toLoopGroup k H A).range) :
    pullbackClass (deRhamMap (LoopFamily.ofLoop g').point) (toSkeleton W) =
      pullbackClass (deRhamMap (functionMap a)) (toSkeleton
        (open Classical in if i ∈ b.support ∧ 0 = n + m i then e else 𝟙_ _)) *
      pullbackClass (deRhamMap (LoopFamily.ofLoop g).point) (toSkeleton W) := by
  obtain ⟨t⟩ := nonempty_translate_hom D i n a g g' h
  have key := CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 (hW i n hn)
  rw [Skeleton.toSkeleton_tensorObj, Tori.toSkeleton_colourPullback,
    Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback] at key
  rw [← Tori.pullbackClass_eq_of_natTrans t, Tori.pullbackClass_deRhamMap_comp, key, map_mul,
    ← Tori.pullbackClass_deRhamMap_comp, ← Tori.pullbackClass_deRhamMap_comp]
  rfl

/-- Multiplication by `h` multiplies the values of `W` by those of `e` at `a`. -/
private def Multiplies (e : sheafColours (affineLine k).deRham)
    (W : sheafColours (framedChains k H 1).deRham) (h : LoopGroup k H A) (a : A) : Prop :=
  ∀ g : LoopGroup k H A, pullbackClass (deRhamMap (LoopFamily.ofLoop (h * g)).point)
      (toSkeleton W) = pullbackClass (deRhamMap (functionMap a)) (toSkeleton e) *
    pullbackClass (deRhamMap (LoopFamily.ofLoop g).point) (toSkeleton W)

variable (he : IsCharacterSheaf e)

include he

private theorem multiplies_one : Multiplies e W (1 : LoopGroup k H A) 0 := fun g => by
  have h := CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 (he.zero A)
  rw [Tori.toSkeleton_colourPullback] at h
  rw [one_mul, h]
  exact (one_mul _).symm

private theorem Multiplies.mul {h h' : LoopGroup k H A} {a a' : A} (hh : Multiplies e W h a)
    (hh' : Multiplies e W h' a') : Multiplies e W (h * h') (a + a') := fun g => by
  have h := CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 (he.add a a')
  rw [Skeleton.toSkeleton_tensorObj, Tori.toSkeleton_colourPullback,
    Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback] at h
  rw [mul_assoc, hh, hh', h, mul_assoc]

private theorem multiplies_sum {J : Type*} (s : Finset J) {i : ι} {r : J → LaurentSeries A}
    {a : J → A} (h : ∀ j ∈ s, Multiplies e W (D.x i (r j)) (a j)) :
    Multiplies e W (D.x i (∑ j ∈ s, r j)) (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, D.x_zero]
    exact multiplies_one he
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, D.x_add]
    exact (h j (Finset.mem_insert_self j s)).mul he
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem multiplies_prod {J : Type*} (l : List J) {f : J → LoopGroup k H A} {a : J → A}
    (h : ∀ j ∈ l, Multiplies e W (f j) (a j)) :
    Multiplies e W (l.map f).prod (l.map a).sum := by
  induction l with
  | nil => exact multiplies_one he
  | cons j l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons]
    exact (h j List.mem_cons_self).mul he (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem IsEquivariantCrystal.multiplies_single (hW : IsEquivariantCrystal D b m e W) {i : ι}
    {n : ℤ} (hn : 0 < n + m i ∨ 0 = n + m i ∧ b.IsPos i) (a : A) :
    Multiplies e W (D.x i (HahnSeries.single n a))
      (open Classical in if i ∈ b.support ∧ 0 = n + m i then a else 0) := fun g => by
  rw [hW.pullbackClass_eq hn (a := a) (g := g) (by rw [inv_mul_cancel]; exact one_mem _)]
  congr 1
  split
  · rfl
  · have h := CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 (he.zero A)
    rw [Tori.toSkeleton_colourPullback] at h
    exact (map_one _).trans h.symm

variable (ν : Y)

private theorem IsEquivariantCrystal.multiplies_orbitParameter (hW : IsEquivariantCrystal D b m e W)
    (s : ℕ → Prop) [DecidablePred s] (i : {i // b.IsPos i}) :
    Multiplies (A := CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) k)) e W
      (D.x i (D.orbitParameter b m ν k s i)) (open Classical in if i.1 ∈ b.support ∧ s 0 then
        (D.orbitParameter b m ν k s i).coeff (-m i) else 0) := by
  classical
  have h := multiplies_sum (D := D) (W := W)
    (A := CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) k)) he
    (Finset.univ : Finset (Fin (m i + D.P.root' i ν).toNat)) (i := i.1)
    (r := fun j => if s j then HahnSeries.single ((j : ℤ) - m i) (MvPolynomial.X ⟨i, j⟩) else 0)
    (a := fun j => if s j then (if i.1 ∈ b.support ∧ 0 = (j : ℤ) - m i + m i then
      MvPolynomial.X ⟨i, j⟩ else 0) else 0) fun j _ => by
        split
        · exact hW.multiplies_single he (by
            rw [sub_add_cancel]
            exact (Nat.eq_zero_or_pos j.1).elim (fun h => Or.inr ⟨by simp [h], i.2⟩)
              fun h => Or.inl (Int.natCast_pos.2 h)) _
        · rw [D.x_zero]
          exact multiplies_one he
  refine (congrArg (Multiplies e W _) ?_).mp h
  have hc (j : Fin (m i + D.P.root' i ν).toNat) : HahnSeries.coeff (if s j then
      HahnSeries.single ((j : ℤ) - m i) (MvPolynomial.X (R := k) (⟨i, j⟩ : D.OrbitIndex b m ν))
        else 0) (-m i) = if s 0 ∧ (j : ℕ) = 0 then MvPolynomial.X ⟨i, j⟩ else 0 := by
    by_cases hj : (j : ℕ) = 0
    · rw [hj]
      by_cases hs : s 0 <;> simp [hs]
    · have : -m i ≠ (j : ℤ) - m i := fun h => hj (by omega)
      by_cases hs : s j <;> simp [hs, hj, HahnSeries.coeff_single_of_ne this]
  rw [HopfAlgebra.CellDatum.orbitParameter, HahnSeries.coeff_sum]
  simp only [hc]
  by_cases hi : i.1 ∈ b.support ∧ s 0
  · rw [if_pos hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (j : ℕ) = 0
    · rw [hj]
      simp [hi.1, hi.2]
    · simp [hj, @eq_comm ℤ 0]
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : (j : ℕ) = 0
    · rw [hj]
      by_cases hs : s 0
      · simp [show i.1 ∉ b.support from fun h => hi ⟨h, hs⟩]
      · simp [hs]
    · simp [hj, @eq_comm ℤ 0]

/-- **The values of an equivariant crystal on an orbit.** -/
theorem IsEquivariantCrystal.nonempty_orbitPoint_iso (hW : IsEquivariantCrystal D b m e W)
    (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (ν : Y) :
    Nonempty ((colourPullback (deRhamMap (orbitPoint D b m ν))).obj W ≅
      (colourPullback (deRhamMap (functionMap (D.orbitCharacter b m ν k)))).obj e ⊗
        (colourPullback (deRhamMap (ClassicalPrestack.toFinal _))).obj
          (loopValue W (D.tpow (ofAdd ν)))) := by
  classical
  have h (s : ℕ → Prop) [DecidablePred s] := multiplies_prod (W := W)
    (A := CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) k)) he D.lpos
    (f := fun i => if hi : b.IsPos i then D.x i (D.orbitParameter b m ν k s ⟨i, hi⟩) else 1)
    (a := fun i => if hi : b.IsPos i then (if i ∈ b.support ∧ s 0 then
        (D.orbitParameter b m ν k s ⟨i, hi⟩).coeff (-m i) else 0) else 0) fun i _ => by
      split
      · exact hW.multiplies_orbitParameter he ν s ⟨i, _⟩
      · exact multiplies_one he
  have h₀ := (h (· = 0)).mul he (h (· ≠ 0)) (constantLoop k H _ (D.tpow (ofAdd ν)))
  refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ?_
  rw [Skeleton.toSkeleton_tensorObj, Tori.toSkeleton_colourPullback,
    Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback, loopValue,
    Tori.toSkeleton_colourPullback, ← Tori.pullbackClass_deRhamMap_comp]
  rw [← point_constantLoop]
  refine h₀.trans (congrArg (fun a => pullbackClass (deRhamMap (functionMap a)) _ * _) ?_)
  have h₁ : ((D.lpos.map fun i => if hi : b.IsPos i then (if i ∈ b.support ∧ (0 : ℕ) ≠ 0 then
      (D.orbitParameter b m ν k (· ≠ 0) ⟨i, hi⟩).coeff (-m i) else 0) else 0).sum :
        MvPolynomial (D.OrbitIndex b m ν) k) = 0 := List.sum_eq_zero fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    simp
  refine (congrArg (_ + ·) h₁).trans ((add_zero _).trans ?_)
  rw [← List.sum_toFinset _ D.lpos_nodup, CellDatum.orbitCharacter]
  refine (Finset.sum_subset (s₁ := b.support) (fun i hi => ?_) fun i _ hi => ?_).symm.trans
    ((Finset.sum_coe_sort b.support _).symm.trans (Finset.sum_congr rfl fun i _ => ?_))
  · exact List.mem_toFinset.2 ((hlpos i).2 (b.isPos_of_mem_support hi))
  · simp [hi]
  · rw [dif_pos (b.isPos_of_mem_support i.2), if_pos ⟨i.2, rfl⟩]

end Classes

end SatakeTheory.MainEquivalence

end
