import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Devissage

/-!
# Induction over finitely many strata

Let `S r`, `O r` be cut out in `W` for `r` in a finite semilattice, with `S (r ⊔ s) = S r ∩ S s`.
Every sheaf on a prestack over `W_dR` is an iterated extension of sheaves that live on one stratum:
they are supported on `S r` and zero on the smaller `S s`.  So a property of sheaves that passes to
extensions holds for all of them if it does for those that live on one stratum.

## Main results

* `SatakeTheory.Tori.induction_strata`: the induction.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite SSet
  DerivedGeometry InfinityCat InfinityFoundations

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {U : Prestack k}
  {t : U ⟶ deRham W} {S O S' O' S'' O'' : Set W.obj}
  [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [iZ : ∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [iA : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [iT : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]

omit iH iZ iA iT in
/-- A sheaf supported on a locus is zero on a second one as soon as it is on the intersection. -/
theorem AcyclicOver.isZero_restrictTo_of_inter (h : CutOut W S O) (h' : CutOut W S' O')
    (h'' : CutOut W S'' O'') (hS : S'' = S ∩ S') {N : qcohHo.obj (op U)} (hN : AcyclicOver t O' N)
    (H : IsZero ((restrictTo t h'').obj N)) : IsZero ((restrictTo t h).obj N) :=
  (IsZero.iff_id_eq_zero _).2 ((hN.subsingleton_restrictTo h h' h'' hS
    ⟨fun a b => H.eq_of_src a b⟩).allEq _ _)

variable (hψ : ∀ T : Prestack k,
    letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
    ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
      ∀ K : Triangle (qcohHo.obj (op T)),
        K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]

/-- A sheaf that is zero on a locus is zero on the smaller ones. -/
theorem isZero_restrictTo_mono (h : CutOut W S O) (h' : CutOut W S' O') (hS : S' ⊆ S)
    {N : qcohHo.obj (op U)} (H : IsZero ((restrictTo t h).obj N)) :
    IsZero ((restrictTo t h').obj N) := by
  let φ := subprestack.map (subprestack.preimage_closed h.deRhamSet_closed t) (𝟙 U)
    (subprestack.preimage_closed h'.deRhamSet_closed t) fun _ hx => hS hx
  have e : restrictTo t h' = restrictTo t h ⋙ sheafPullback φ :=
    (congrArg sheafPullback ((subprestack.map_ι _ _ _ _).trans (Category.comp_id _)).symm).trans
      (sheafPullback_comp _ _)
  have H' : IsZero ((sheafPullback φ).obj ((restrictTo t h).obj N)) :=
    (sheafPullback φ).map_isZero H
  rw [e]
  exact H'

include hψ in
variable (t) in
/-- The triangle of a locus keeps sheaves zero on smaller loci. -/
theorem exists_stratumTriangle (h : CutOut W S O) (M : qcohHo.obj (op U)) :
    ∃ (N C : qcohHo.obj (op U)) (f : N ⟶ M) (g : M ⟶ C) (d : C ⟶ N⟦(1 : ℤ)⟧),
      Triangle.mk f g d ∈ distTriang (qcohHo.obj (op U)) ∧ AcyclicOver t O N ∧
      AcyclicOver t S C ∧ ∀ {S' O' : Set W.obj} (h' : CutOut W S' O'), S' ⊆ S →
        IsZero ((restrictTo t h').obj M) → IsZero ((restrictTo t h').obj N) := by
  obtain ⟨N, C, f, g, d, hT, hN, hC, -⟩ := exists_locusTriangle t hψ h M
  have hfS : IsIso ((restrictTo t h).map f) := by
    refine (Triangle.isZero₃_iff_isIso₁ _ ((restrictTo t h).map_distinguished _ hT)).1 ?_
    exact hC.isZero_restrictTo h
  refine ⟨N, C, f, g, d, hT, hN, hC, fun h' hS hM => ?_⟩
  obtain ⟨F, hF⟩ := exists_restrictTo_comp t h h' hS
  have hf : IsIso ((restrictTo t h').map f) := by
    rw [hF]
    exact @Functor.map_isIso _ _ _ _ _ _ F _ hfS
  exact hM.of_iso (@asIso _ _ _ _ _ hf)

include hψ in
variable (t) in
/-- **Induction over finitely many strata**: a property of sheaves that passes to extensions holds
for all sheaves if it does for those that are supported on one locus and zero on the smaller
ones. -/
theorem induction_strata {R : Type*} [Finite R] [SemilatticeSup R] [OrderBot R]
    {S O : R → Set W.obj} (h : ∀ r, CutOut W (S r) (O r)) (hS : ∀ r s, S (r ⊔ s) = S r ∩ S s)
    (hbot : S ⊥ = Set.univ) {P : ObjectProperty (qcohHo.obj (op U))}
    (hP : ∀ T ∈ distTriang (qcohHo.obj (op U)), P T.obj₁ → P T.obj₃ → P T.obj₂)
    (hstratum : ∀ r N, AcyclicOver t (O r) N →
      (∀ s > r, IsZero ((restrictTo t (h s)).obj N)) → P N)
    (M : qcohHo.obj (op U)) : P M := by
  have hle {r s : R} (hs : r ≤ s) : S s ⊆ S r := by
    rw [← sup_eq_right.2 hs, hS]
    exact Set.inter_subset_left
  induction hn : {r : R | ¬ IsZero ((restrictTo t (h r)).obj M)}.ncard using
    Nat.strong_induction_on generalizing M with
  | _ n ih =>
  subst hn
  rcases Set.eq_empty_or_nonempty {r : R | ¬ IsZero ((restrictTo t (h r)).obj M)} with he | hne
  · obtain ⟨N, C, f, g, d, hT, hN, hC, hz⟩ := exists_stratumTriangle t hψ (h ⊥) M
    have hC' (T : Set W.obj) : AcyclicOver t T C := fun y _ n =>
      hC y (show _ ∈ S ⊥ from hbot ▸ Set.mem_univ _) n
    exact hP _ hT (hstratum ⊥ N hN fun s _ => hz (h s) (hle bot_le)
        (not_not.1 (Set.eq_empty_iff_forall_notMem.1 he s)))
      (hstratum ⊥ C (hC' _) fun s _ => (hC' _).isZero_restrictTo (h s))
  · obtain ⟨r, hr, hmax⟩ := (Set.toFinite _).exists_maximal hne
    obtain ⟨N, C, f, g, d, hT, hN, hC, hz⟩ := exists_stratumTriangle t hψ (h r) M
    have hlt : {s : R | ¬ IsZero ((restrictTo t (h s)).obj C)} ⊂
        {s : R | ¬ IsZero ((restrictTo t (h s)).obj M)} := by
      refine ⟨fun s hs hMs => hs ?_, fun hsub => hsub hr (hC.isZero_restrictTo (h r))⟩
      have hNs := hN.isZero_restrictTo_of_inter (h s) (h r) (h (s ⊔ r)) (hS s r)
        (hz _ (hle le_sup_right) (isZero_restrictTo_mono (h s) (h _) (hle le_sup_left) hMs))
      exact Triangle.isZero₃_of_isZero₁₂ _ ((restrictTo t (h s)).map_distinguished _ hT) hNs hMs
    exact hP _ hT (hstratum r N hN fun s hs => hz (h s) (hle hs.le) (not_not.1 fun hM =>
      hs.not_ge (hmax hM hs.le))) (ih _ (Set.ncard_lt_ncard hlt (Set.toFinite _)) C rfl)

end SatakeTheory.Tori

end
