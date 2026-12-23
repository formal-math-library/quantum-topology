import Canon.LanglandsStatement.RankOne.Poincare
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.ObjectClauses
import Canon.Lemmas.InfinityCat.Operators.TensorTriple
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.Sections.Proofs.WeightLines
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The tautological line bundle generates the line bundles on `pt/𝔾ₘ`

If sheaves on a classifying stack of `𝔾ₘ` over a field of characteristic zero are equivalent,
symmetric monoidally and compatibly with the underlying complexes, to complexes of
representations, then the sheaf of the standard character is a generating line bundle: a line
bundle corresponds to a character `n` in degree zero, so is a power of it or inverse to one.

## Main results

* `LanglandsStatement.mem_connectiveRepresentations_iff_of_equivalence`: the equivalence detects
  connectivity.
* `LanglandsStatement.exists_isGeneratingLineBundle_of_equivalence`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry
open DerivedGeometry.Koszul

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement

open SatakeTheory.RankOne

/-- All positions are sent to the point by the folding map. -/
theorem fibre_fold_eq_univ (n : ℕ) :
    Koszul.fibre (FinPtd.fold.{u} n) (0 : Fin 1) = Finset.univ :=
  Finset.eq_univ_iff_forall.2 fun _ => mem_fibre.2 rfl

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj} {π : Prestack.point k ⟶ Z}
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}}
  {l : nerve (ComoduleTuple k (AddMonoidAlgebra k ℤ)) ⟶ L}
  {L₀ : SSet.{u + 1}} {p₀ : L₀ ⟶ NFin.{u + 1}} {l₀ : nerve (ComoduleTuple k k) ⟶ L₀}

/-- **The equivalence detects connectivity**: a sheaf is connective exactly when its complex of
representations is. -/
theorem mem_connectiveRepresentations_iff_of_equivalence
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (hπ : IsTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) η π)
    (h : IsDerivedRepresentationCategory k (AddMonoidAlgebra k ℤ) p l)
    (h₀ : IsDerivedRepresentationCategory k k p₀ l₀)
    {Φ : L ⟶ L₀} (hΦ : Φ ≫ p₀ = p)
    (hlΦ : AreNaturallyEquivalentOver p₀ (l ≫ Φ)
      (nerveMap (ComoduleTuple.restrict (Bialgebra.counitBialgHom k (AddMonoidAlgebra k ℤ))) ≫ l₀))
    {J : (Vect k : SSet.{u + 1}) ⟶ L₀}
    (hlJ : AreNaturallyEquivalentOver p₀ (constantForms (groundSemifree k) ≫ J)
      (nerveMap (SemifreeOperators.toComoduleTuple k) ≫ l₀))
    {F : (Prestack.QCohTensor Z : SSet.{u + 1}) ⟶ L} (hF : F ≫ p = Prestack.qcohProj Z)
    (hFΦ : AreNaturallyEquivalentOver p₀ (F ≫ Φ)
      (Prestack.pullback π ≫
        Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k) ≫ J))
    (x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    (InfinityCat.underlyingMap F hF).app (op ⦋0⦌) x ∈ connectiveRepresentations p l ↔
      Prestack.IsConnectiveSheaf Z x := by
  obtain ⟨Q, hQw, -, hQM⟩ := exists_module_of_presented π h₀ hΦ hlΦ hlJ hF hFΦ x
  change _ ↔ x ∈ Prestack.connectiveSheaves Z
  rw [mem_connectiveSheaves_iff_groundPoint hT hη hπ x, hQw]
  constructor
  · rintro ⟨M, hMx, hv⟩ a n hn
    exact ((hQM M hMx).1 n).1 (hv n hn)
  · intro hv
    obtain ⟨M, hMx⟩ := h.exists_isPresentedBy ((InfinityCat.underlyingMap F hF).app (op ⦋0⦌) x)
    exact ⟨M, hMx, fun n hn => ((hQM M hMx).1 n).2 (hv (0 : Fin 1) n hn)⟩

/-- **Existence of a generating line bundle on `pt/𝔾ₘ`**, from an equivalence of sheaves with
complexes of representations that lifts pullback to the point. -/
theorem exists_isGeneratingLineBundle_of_equivalence
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (hπ : IsTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) η π)
    (hp : IsSymmetricMonoidal p)
    (hl : IsSymMonFunctor (ComoduleTuple.proj k (AddMonoidAlgebra k ℤ)) p l)
    (h : IsDerivedRepresentationCategory k (AddMonoidAlgebra k ℤ) p l)
    (h₀ : IsDerivedRepresentationCategory k k p₀ l₀)
    {Φ : L ⟶ L₀} (hΦ : Φ ≫ p₀ = p)
    (hlΦ : AreNaturallyEquivalentOver p₀ (l ≫ Φ)
      (nerveMap (ComoduleTuple.restrict (Bialgebra.counitBialgHom k (AddMonoidAlgebra k ℤ))) ≫ l₀))
    {J : (Vect k : SSet.{u + 1}) ⟶ L₀}
    (hlJ : AreNaturallyEquivalentOver p₀ (constantForms (groundSemifree k) ≫ J)
      (nerveMap (SemifreeOperators.toComoduleTuple k) ≫ l₀))
    {F : (Prestack.QCohTensor Z : SSet.{u + 1}) ⟶ L}
    (hF : IsSymMonFunctor (Prestack.qcohProj Z) p F) (hFe : InfinityCat.IsEquivalence F)
    (hFΦ : AreNaturallyEquivalentOver p₀ (F ≫ Φ)
      (Prestack.pullback π ≫
        Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k) ≫ J)) :
    ∃ L₁, Prestack.IsGeneratingLineBundle Z L₁ := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hM := isCoCartesianFamily_moduleFamilyProj k
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, Prestack.qcohProj Z, Prestack.isSymmetricMonoidal_qcohProj hM Z⟩
  have hC := C.isSymmetricMonoidal.isCoCartesianFibration
  have hD := hp.isCoCartesianFibration
  have := hC.1
  have : Quasicategory (underlying C.proj : SSet.{u + 1}) := quasicategory_fibre C.proj (NFin.pt 1)
  obtain ⟨-, -, g, hg, hgc, h₁, h₂⟩ :=
    CatTransfer.exists_inverse_preserving hC hD (hFe.isEquivalenceOver hC hD hF.1)
  let F₁ := InfinityCat.underlyingMap F hF.1
  let G₁ := InfinityCat.underlyingMap g hg
  have hconn : ∀ x, F₁.app (op ⦋0⦌) x ∈ connectiveRepresentations p l ↔
      Prestack.IsConnectiveSheaf Z x :=
    mem_connectiveRepresentations_iff_of_equivalence hT hη hπ h h₀ hΦ hlΦ hlJ hF.1 hFΦ
  -- the sheaves of the weight lines
  obtain ⟨m, hm, -⟩ := id h
  let o : ComoduleComplex k (AddMonoidAlgebra k ℤ) → (underlying p : SSet.{u + 1}) _⦋0⦌ :=
    fun N => m.app (op ⦋0⦌) (ComoduleTuple.objectVertex N)
  have ho : ∀ N, (o N).1 = l.app (op ⦋0⦌) (ComoduleTuple.objectVertex N).1 := fun N =>
    congrArg (fun φ : (underlying (ComoduleTuple.proj k _) : SSet.{u + 1}) ⟶ L =>
      φ.app (op ⦋0⦌) (ComoduleTuple.objectVertex N)) hm
  choose N hN using ComoduleComplex.exists_isWeightLine (k := k) (X := ℤ)
  let Ls : ℤ → (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌ := fun χ => G₁.app (op ⦋0⦌) (o (N χ))
  have hconnLs : ∀ χ, Prestack.IsConnectiveSheaf Z (Ls χ) := fun χ => by
    obtain ⟨y, hy, ⟨i⟩⟩ := h₂.exists_iso_hoObj (o (N χ)).1 (F₁.app (op ⦋0⦌) (Ls χ)) rfl
    obtain rfl : y = o (N χ) := Subtype.ext hy
    refine (hconn _).1 ⟨N χ, ⟨h, o (N χ), ho _, ⟨i⟩⟩, fun n hn x hx => ?_⟩
    obtain rfl : x = 0 := (Submodule.mem_bot k).1 (((hN χ).deg_eq_bot hn.ne).le hx.1)
    exact zero_mem _
  have htensor : ∀ {n : ℕ} (χ : Fin n → ℤ),
      IsTensorOf (Prestack.qcohProj Z) (fun i => (Ls (χ i)).1) (Ls (∑ i, χ i)).1 := fun {n} χ => by
    have hw := ComoduleComplex.IsWeightLine.tensor (S :=
      Koszul.fibre (FinPtd.fold.{u} n) (0 : Fin 1))
      fun a _ => hN (χ a)
    rw [show ∑ i ∈ Koszul.fibre (FinPtd.fold.{u} n) (0 : Fin 1), χ i = ∑ i, χ i from
      congrArg (fun S : Finset (Fin n) => ∑ i ∈ S, χ i) (fibre_fold_eq_univ n)] at hw
    have e := hw.nonempty_point_iso (hN (∑ i, χ i))
    have ht := ComoduleTuple.isTensorOf_app_of_iso hl (M := fun i => N (χ i)) e.some
    simp only [← ho] at ht
    exact ht.map ⟨hg, hgc⟩
  have htwo : ∀ a b, IsTensorOf (Prestack.qcohProj Z) ![(Ls a).1, (Ls b).1] (Ls (a + b)).1 :=
    fun a b => by
      have := htensor ![a, b]
      rw [Fin.sum_univ_two] at this
      refine (congrArg (fun v => IsTensorOf (Prestack.qcohProj Z) v _) (funext fun i => ?_)).mp this
      fin_cases i <;> rfl
  have hnil : IsTensorOf (Prestack.qcohProj Z) ![] (Ls 0).1 := by
    have := htensor ![]
    rw [Fin.sum_univ_zero] at this
    exact (congrArg (fun v => IsTensorOf (Prestack.qcohProj Z) v _)
      (funext fun i => i.elim0)).mp this
  refine ⟨Ls 1, ⟨hconnLs 1, Ls (-1), hconnLs _, (Ls 0).1, ?_, hnil⟩, fun M hM' => ?_⟩
  · have := htwo 1 (-1)
    rwa [add_neg_cancel] at this
  -- a line bundle is the sheaf of a weight line
  obtain ⟨hMc, M', hM'c, t, ht, ht₀⟩ := hM'
  obtain ⟨χ, K, hK, -, z, hz, ⟨a⟩⟩ := h.exists_isPresentedBy_isWeightLine hp hl
    ((hconn M).2 hMc) ((hconn M').2 hM'c) (t := F.app _ t)
    ((congrArg (fun v => IsTensorOf p v _) (funext fun i => by fin_cases i <;> rfl)).mp (ht.map hF))
    ((congrArg (fun v => IsTensorOf p v _) (funext fun i => i.elim0)).mp (ht₀.map hF))
  obtain ⟨z', w', hz', hw', ⟨b⟩⟩ := h.exists_iso_of_quasiIso (hK.nonempty_point_iso (hN χ)).some.hom
    inferInstance
  obtain rfl : z' = z := Subtype.ext (hz'.trans hz.symm)
  obtain rfl : w' = o (N χ) := Subtype.ext (hw'.trans (ho _).symm)
  obtain ⟨x, hx, ⟨c⟩⟩ := h₁.exists_iso_hoObj M.1 M rfl
  obtain rfl : x = G₁.app (op ⦋0⦌) (F₁.app (op ⦋0⦌) M) := Subtype.ext hx
  let d : hoObj M ≅ hoObj (Ls χ) :=
    c ≪≫ (hoFunctor.map G₁).toFunctor.mapIso (a ≪≫ b)
  rcases le_or_gt 0 χ with hχ | hχ
  · refine ⟨χ.toNat, Ls χ, ?_, Or.inl ⟨d⟩⟩
    have := htensor fun _ : Fin χ.toNat => (1 : ℤ)
    rwa [Fin.sum_const, nsmul_one, Int.toNat_of_nonneg hχ] at this
  · refine ⟨(-χ).toNat, Ls (-χ), ?_, Or.inr ?_⟩
    · have := htensor fun _ : Fin (-χ).toNat => (1 : ℤ)
      rwa [Fin.sum_const, nsmul_one, Int.toNat_of_nonneg (by omega)] at this
    obtain ⟨s, w, r₀, r₁, r, ⟨hr₀, cr₀⟩, ⟨hr₁, cr₁⟩, hr, cr⟩ :=
      exists_isTensorTriple (C := C) M (Ls (-χ))
    have hw : IsTensorOf (Prestack.qcohProj Z) ![M.1, (Ls (-χ)).1] w.1 :=
      ⟨s, Fin.forall_fin_two.2 ⟨⟨r₀, cr₀, hr₀⟩, ⟨r₁, cr₁, hr₁⟩⟩, r, cr, hr⟩
    refine ⟨w.1, hw, ?_⟩
    have h0 := htwo χ (-χ)
    rw [add_neg_cancel] at h0
    obtain ⟨e₁⟩ := nonempty_iso_tensor_of_isTensorOf (C := C) (x := M) (y := Ls (-χ)) hw
      (underlyingColour (C := C) w).2
    obtain ⟨e₂⟩ := nonempty_iso_tensor_of_isTensorOf (C := C) (x := Ls χ) (y := Ls (-χ)) h0
      (underlyingColour (C := C) (Ls 0)).2
    have := isEquivalence_underlyingToColours (C := C)
    let e : hoObj w ≅ hoObj (Ls 0) := (underlyingToColours C).preimageIso
      (e₁ ≪≫ MonoidalCategory.whiskerRightIso ((underlyingToColours C).mapIso d) _ ≪≫ e₂.symm)
    obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq e.hom
    obtain ⟨_, -, e₀, he₀, hpe₀⟩ := hnil
    obtain ⟨v, hv, hvc, hvt⟩ := IsUnitVertex.of_isInvertibleEdge hC.1 (x := Ls 0) (y := w)
      ⟨e₀.edge, hpe₀, he₀, e₀.tgt_eq⟩ (f := f)
      ((InfinityCat.isInvertibleEdge_iff_isIso_class f).2 (hf ▸ e.isIso_hom))
    exact ⟨_, fun i => i.elim0, SSet.Edge.mk v rfl hvt, hvc, hv⟩

end SatakeTheory.RankOne.LanglandsStatement

end
