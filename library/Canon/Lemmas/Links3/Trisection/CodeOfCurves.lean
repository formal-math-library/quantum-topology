/-
The code of three systems of any numbers of curves on an oriented surface.
-/
import Canon.Lemmas.HandleCalculus.Trisection.CodeUnique

/-!
# The code of three systems of curves

Three systems of oriented based closed curves on an oriented surface have a code that lists the
crossings on every curve, as a trisection diagram has one.  The systems may have different numbers
of curves.

## Main definitions

* `HandleCalculus.TripleCode.IsCodeOf o α β κ L`: `L` is the code of the systems `α`, `β`, `κ`.
* `HandleCalculus.TripleCode.unlinked`: the code without crossings.

## Main results

* `HandleCalculus.TripleCode.isCodeOf_ofCode_iff`: the code of a trisection diagram.
* `HandleCalculus.TripleCode.value_eq_of_isCodeOf`: two codes of the same curves have the same
  values.
* `HandleCalculus.TripleCode.isCodeOf_unlinked`, `HandleCalculus.TripleCode.value_unlinked`: the
  code of curves that do not meet, and its value.
-/

open Set
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.TripleCode

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {gA gB gC nAB nBC nCA nAB' nBC' nCA' : ℕ}

/-- The angles `p` of the crossings lie in one turn and increase along the lists. -/
def IsAngles {g : ℕ} {X : Type*} (L : Fin g → List X) (p : X → ℝ) : Prop :=
  (∀ x, p x ∈ Ico 0 (2 * π)) ∧ ∀ i, (L i).Pairwise fun x y => p x < p y

/-- The crossings of the curves of `a` with those of `b` are recorded by the lists `La` and `Lb`,
the angles `pa` and `pb` and the signs `ε`. -/
def IsSystemPairCode (o : Manifold.Orientation (𝓡 2) S) {g g' n : ℕ} {X Y : Type*}
    (a : Fin g → Circle → S) (b : Fin g' → Circle → S) (La : Fin g → List X)
    (Lb : Fin g' → List Y) (ιa : Fin n → X) (ιb : Fin n → Y) (pa : X → ℝ) (pb : Y → ℝ)
    (ε : Fin n → ℤˣ) : Prop :=
  ∀ i j, Trisection.IsPairCode o (fun _ : Fin 1 => a i) (fun _ => b j) (fun _ => La i)
    (fun _ => Lb j) ιa ιb pa pb ε

/-- The code `L` is that of the three systems `α`, `β`, `κ` of closed curves on the oriented surface
`S`, for the orientations and base points that their parametrisations give: each crossing of curves
of two systems is listed once on each of the two curves, by increasing angle, and has its sign. -/
def IsCodeOf (o : Manifold.Orientation (𝓡 2) S) (α : Fin gA → Circle → S)
    (β : Fin gB → Circle → S) (κ : Fin gC → Circle → S)
    (L : TripleCode gA gB gC (Fin nAB) (Fin nBC) (Fin nCA)) : Prop :=
  L.IsSimple ∧ ∃ (pA : Fin nAB ⊕ Fin nCA → ℝ) (pB : Fin nAB ⊕ Fin nBC → ℝ)
      (pC : Fin nBC ⊕ Fin nCA → ℝ),
    IsAngles L.curveA pA ∧ IsAngles L.curveB pB ∧ IsAngles L.curveC pC ∧
    IsSystemPairCode o α β L.curveA L.curveB Sum.inl Sum.inl pA pB L.signAB ∧
    IsSystemPairCode o β κ L.curveB L.curveC Sum.inr Sum.inl pB pC L.signBC ∧
    IsSystemPairCode o κ α L.curveC L.curveA Sum.inr Sum.inr pC pA L.signCA

/-- For two systems with the same number of curves this is the record of `Trisection.IsPairCode`. -/
theorem isSystemPairCode_iff {o : Manifold.Orientation (𝓡 2) S} {g n : ℕ} {X Y : Type*}
    {a b : Fin g → Circle → S} {La : Fin g → List X} {Lb : Fin g → List Y} {ιa : Fin n → X}
    {ιb : Fin n → Y} {pa : X → ℝ} {pb : Y → ℝ} {ε : Fin n → ℤˣ} :
    IsSystemPairCode o a b La Lb ιa ιb pa pb ε ↔
      Trisection.IsPairCode o a b La Lb ιa ιb pa pb ε :=
  ⟨fun h => ⟨fun i j => (h i j).1 0 0, fun i j => (h i j).2 0 0⟩,
    fun h i j => ⟨fun _ _ => h.1 i j, fun _ _ => h.2 i j⟩⟩

/-- The code of a trisection diagram is that of its three systems of curves. -/
theorem isCodeOf_ofCode_iff {T : Trisection.Diagram} {D : Trisection.Code T.genus} :
    (ofCode D).IsCodeOf T.surface.orientation (T.curve 0) (T.curve 1) (T.curve 2) ↔
      Trisection.IsCode T D := by
  simp only [IsCodeOf, isSystemPairCode_iff, IsAngles]
  constructor
  · rintro ⟨-, pA, pB, pC, hA, hB, hC, h1, h2, h3⟩
    exact ⟨pA, pB, pC, hA.1, hB.1, hC.1, hA.2, hB.2, hC.2, h1, h2, h3⟩
  · rintro ⟨pA, pB, pC, rA, rB, rC, sA, sB, sC, h1, h2, h3⟩
    exact ⟨isSimple_ofCode D, pA, pB, pC, ⟨rA, sA⟩, ⟨rB, sB⟩, ⟨rC, sC⟩, h1, h2, h3⟩

/-- Two records of the crossings of two systems correspond, keeping curves, angles and signs. -/
theorem exists_equiv_of_isSystemPairCode {o : Manifold.Orientation (𝓡 2) S} {g g' n n' : ℕ}
    {X X' Y Y' : Type*} {a : Fin g → Circle → S} {b : Fin g' → Circle → S} {La : Fin g → List X}
    {La' : Fin g → List X'} {Lb : Fin g' → List Y} {Lb' : Fin g' → List Y'} {ιa : Fin n → X}
    {ιa' : Fin n' → X'} {ιb : Fin n → Y} {ιb' : Fin n' → Y'} {pa : X → ℝ} {pa' : X' → ℝ}
    {pb : Y → ℝ} {pb' : Y' → ℝ} {ε : Fin n → ℤˣ} {ε' : Fin n' → ℤˣ}
    (h : IsSystemPairCode o a b La Lb ιa ιb pa pb ε)
    (h' : IsSystemPairCode o a b La' Lb' ιa' ιb' pa' pb' ε')
    (hι : Function.Injective ιa) (hι' : Function.Injective ιa')
    (sa : IsAngles La pa) (sb : IsAngles Lb pb) (sa' : IsAngles La' pa') (sb' : IsAngles Lb' pb')
    (ha : (List.ofFn La).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn La).flatten)
    (hb : (List.ofFn Lb).flatten.Nodup ∧ ∀ y, y ∈ (List.ofFn Lb).flatten)
    (ha' : (List.ofFn La').flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn La').flatten)
    (hb' : (List.ofFn Lb').flatten.Nodup ∧ ∀ y, y ∈ (List.ofFn Lb').flatten) :
    ∃ e : Fin n ≃ Fin n', ∀ x,
      (∀ i, ιa x ∈ La i → ιa' (e x) ∈ La' i ∧ pa' (ιa' (e x)) = pa (ιa x)) ∧
      (∀ j, ιb x ∈ Lb j → ιb' (e x) ∈ Lb' j ∧ pb' (ιb' (e x)) = pb (ιb x)) ∧
      ε' (e x) = ε x := by
  have key : ∀ x, ∃ i j y, ιa x ∈ La i ∧ ιb x ∈ Lb j ∧ ιa' y ∈ La' i ∧ ιb' y ∈ Lb' j ∧
      pa' (ιa' y) = pa (ιa x) ∧ pb' (ιb' y) = pb (ιb x) ∧ ε' y = ε x := fun x => by
    obtain ⟨_, hl, hxi⟩ := List.mem_flatten.1 (ha.2 (ιa x))
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
    obtain ⟨_, hl, hxj⟩ := List.mem_flatten.1 (hb.2 (ιb x))
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    have hc := (h i j).1 0 0 x hxi hxj
    obtain ⟨y, hyi, hyj, hyp, hyq⟩ := (h' i j).2 0 0 _ (sa.1 _) _ (sb.1 _) hc.1
    have hc' := (h' i j).1 0 0 y hyi hyj
    rw [hyp, hyq] at hc'
    exact ⟨i, j, y, hxi, hxj, hyi, hyj, hyp, hyq, sign_unique hc hc'⟩
  choose fi fj f h1 h2 h3 h4 h5 h6 h7 using key
  have hinj : Function.Injective f := fun x x' hxx => by
    have hi : fi x = fi x' := by
      by_contra hne
      exact notMem_of_nodup_flatten ha'.1 hne (h3 x') (hxx ▸ h3 x)
    refine hι (eq_of_mem_of_angle_eq (sa.2 (fi x')) (hi ▸ h1 x) (h1 x') ?_)
    rw [← h5 x, ← h5 x', hxx]
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨_, hl, hyi⟩ := List.mem_flatten.1 (ha'.2 (ιa' y))
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
    obtain ⟨_, hl, hyj⟩ := List.mem_flatten.1 (hb'.2 (ιb' y))
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    obtain ⟨x, hxi, hxj, hxp, hxq⟩ :=
      (h i j).2 0 0 _ (sa'.1 _) _ (sb'.1 _) ((h' i j).1 0 0 y hyi hyj).1
    refine ⟨x, hι' (eq_of_mem_of_angle_eq (sa'.2 i) ?_ hyi ((h5 x).trans hxp))⟩
    have hi : fi x = i := by
      by_contra hne
      exact notMem_of_nodup_flatten ha.1 hne hxi (h1 x)
    exact hi ▸ h3 x
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun x => ⟨fun i hi => ?_, fun j hj => ?_, h7 x⟩⟩
  · obtain rfl : fi x = i := by
      by_contra hne
      exact notMem_of_nodup_flatten ha.1 hne hi (h1 x)
    exact ⟨h3 x, h5 x⟩
  · obtain rfl : fj x = j := by
      by_contra hne
      exact notMem_of_nodup_flatten hb.1 hne hj (h2 x)
    exact ⟨h4 x, h6 x⟩

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]

/-- Two codes of the same curves have the same values. -/
theorem value_eq_of_isCodeOf {o : Manifold.Orientation (𝓡 2) S} {α : Fin gA → Circle → S}
    {β : Fin gB → Circle → S} {κ : Fin gC → Circle → S}
    {L : TripleCode gA gB gC (Fin nAB) (Fin nBC) (Fin nCA)}
    {L' : TripleCode gA gB gC (Fin nAB') (Fin nBC') (Fin nCA')} (h : L.IsCodeOf o α β κ)
    (h' : L'.IsCodeOf o α β κ) (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) (ΛA : A) (ΛB : B) (ΛC : C) :
    L'.value P Q R ΛA ΛB ΛC = L.value P Q R ΛA ΛB ΛC := by
  obtain ⟨hL, pA, pB, pC, sA, sB, sC, hab, hbc, hca⟩ := h
  obtain ⟨hL', qA, qB, qC, sA', sB', sC', hab', hbc', hca'⟩ := h'
  obtain ⟨e₁, he₁⟩ := exists_equiv_of_isSystemPairCode hab hab' Sum.inl_injective Sum.inl_injective
    sA sB sA' sB' hL.curveA_once hL.curveB_once hL'.curveA_once hL'.curveB_once
  obtain ⟨e₂, he₂⟩ := exists_equiv_of_isSystemPairCode hbc hbc' Sum.inr_injective Sum.inr_injective
    sB sC sB' sC' hL.curveB_once hL.curveC_once hL'.curveB_once hL'.curveC_once
  obtain ⟨e₃, he₃⟩ := exists_equiv_of_isSystemPairCode hca hca' Sum.inr_injective Sum.inr_injective
    sC sA sC' sA' hL.curveC_once hL.curveA_once hL'.curveC_once hL'.curveA_once
  refine TripleCode.value_equiv P Q R ΛA ΛB ΛC L L' (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    e₁ e₂ e₃ ?_ ?_ ?_ (fun x => (he₁ x).2.2) (fun x => (he₂ x).2.2) fun x => (he₃ x).2.2
  · refine eq_map_of_angles sA.2 sA'.2 hL.curveA_once hL'.curveA_once.1 (e₁.sumCongr e₃)
      fun i x hx => ?_
    rcases x with x | x
    exacts [(he₁ x).1 i hx, (he₃ x).2.1 i hx]
  · refine eq_map_of_angles sB.2 sB'.2 hL.curveB_once hL'.curveB_once.1 (e₁.sumCongr e₂)
      fun i x hx => ?_
    rcases x with x | x
    exacts [(he₁ x).2.1 i hx, (he₂ x).1 i hx]
  · refine eq_map_of_angles sC.2 sC'.2 hL.curveC_once hL'.curveC_once.1 (e₂.sumCongr e₃)
      fun i x hx => ?_
    rcases x with x | x
    exacts [(he₂ x).2.1 i hx, (he₃ x).1 i hx]

variable (gA gB gC) in
/-- The code without crossings. -/
def unlinked : TripleCode gA gB gC (Fin 0) (Fin 0) (Fin 0) :=
  ⟨fun _ => [], fun _ => [], fun _ => [], Fin.elim0, Fin.elim0, Fin.elim0⟩

/-- Systems of curves that do not meet each other have the code without crossings. -/
theorem isCodeOf_unlinked {o : Manifold.Orientation (𝓡 2) S} {α : Fin gA → Circle → S}
    {β : Fin gB → Circle → S} {κ : Fin gC → Circle → S}
    (hαβ : ∀ i j, Disjoint (range (α i)) (range (β j)))
    (hβκ : ∀ i j, Disjoint (range (β i)) (range (κ j)))
    (hκα : ∀ i j, Disjoint (range (κ i)) (range (α j))) :
    (unlinked gA gB gC).IsCodeOf o α β κ :=
  ⟨⟨by simp [unlinked], by simp [unlinked], by simp [unlinked]⟩, fun _ => 0, fun _ => 0, fun _ => 0,
    ⟨fun x => isEmptyElim x, fun _ => List.Pairwise.nil⟩,
    ⟨fun x => isEmptyElim x, fun _ => List.Pairwise.nil⟩,
    ⟨fun x => isEmptyElim x, fun _ => List.Pairwise.nil⟩,
    fun i j => ⟨fun _ _ x => x.elim0, fun _ _ _ _ _ _ h =>
      (disjoint_left.1 (hαβ i j) ⟨_, rfl⟩ ⟨_, h.symm⟩).elim⟩,
    fun i j => ⟨fun _ _ x => x.elim0, fun _ _ _ _ _ _ h =>
      (disjoint_left.1 (hβκ i j) ⟨_, rfl⟩ ⟨_, h.symm⟩).elim⟩,
    fun i j => ⟨fun _ _ x => x.elim0, fun _ _ _ _ _ _ h =>
      (disjoint_left.1 (hκα i j) ⟨_, rfl⟩ ⟨_, h.symm⟩).elim⟩⟩

/-- Without crossings each curve gives the counit of its element. -/
theorem value_unlinked (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
    (ΛA : A) (ΛB : B) (ΛC : C) : (unlinked gA gB gC).value P Q R ΛA ΛB ΛC =
      Coalgebra.counit (R := k) ΛA ^ gA * Coalgebra.counit (R := k) ΛB ^ gB *
        Coalgebra.counit (R := k) ΛC ^ gC := by
  simp [unlinked, value, curvesValue]

end HandleCalculus.TripleCode

end
