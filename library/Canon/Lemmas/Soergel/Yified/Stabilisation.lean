import Canon.Lemmas.Soergel.Yified.StabilisationHochschild
import Canon.Lemmas.Soergel.Yified.RelationEquiv
import Canon.Lemmas.Soergel.Stabilisation

/-!
# The y-ified homology of a stabilised word

Adding a strand and a crossing of the last two strands to a labelled braid word, the new strand
with the label of the one before it, gives a word related to the old one by `Soergel.YifiedRel`.

## Main results

* `Soergel.yifiedRel_stabilisation`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

open BimoduleComplex TwistedAction

variable {k : Type} [CommRing k] {ι : Type}

theorem trans_comp_of_intertwine {A B C : Type} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] {e₁ : A ≃ₗ[k] B} {e₂ : B ≃ₗ[k] C}
    {P : Module.End k A} {Q : Module.End k B} {R : Module.End k C}
    (h₁ : e₁.toLinearMap ∘ₗ P = Q ∘ₗ e₁.toLinearMap)
    (h₂ : e₂.toLinearMap ∘ₗ Q = R ∘ₗ e₂.toLinearMap) :
    (e₁.trans e₂).toLinearMap ∘ₗ P = R ∘ₗ (e₁.trans e₂).toLinearMap := by
  rw [LinearEquiv.coe_trans, LinearMap.comp_assoc, h₁, ← LinearMap.comp_assoc, h₂,
    LinearMap.comp_assoc]

theorem map_trans_of_map {A B C : Type} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] {e₁ : A ≃ₗ[k] B} {e₂ : B ≃ₗ[k] C}
    {p : Submodule k A} {q : Submodule k B} {r : Submodule k C}
    (h₁ : p.map e₁.toLinearMap = q) (h₂ : q.map e₂.toLinearMap = r) :
    p.map (e₁.trans e₂).toLinearMap = r := by
  rw [LinearEquiv.coe_trans, Submodule.map_comp, h₁, h₂]

namespace TwistedAction

variable {m : ℕ} {M : BimoduleComplex k (m + 1)} {σ : Equiv.Perm (Fin (m + 1))}

theorem hochschildEnd_posModelXi (T : TwistedAction M σ) (i : Fin (m + 1)) :
    M.posModel.hochschildEnd Finset.univ (T.posModelXi i) =
      M.posModel.hochschildEnd Finset.univ (M.posOperator ⟨T.ξ i, T.xi_mem_biCentralizer i⟩ (-1)) :=
  rfl

theorem hochschildEnd_negModelXi (T : TwistedAction M σ) (i : Fin (m + 1)) :
    M.negModel.hochschildEnd Finset.univ (T.negModelXi i) =
      M.negModel.hochschildEnd Finset.univ (M.negOperator ⟨T.ξ i, T.xi_mem_biCentralizer i⟩ (-1)) :=
  rfl

/-- The homology of the model of a positive stabilisation is that of the old word, with the
tridegree shifted by `(1, 0, -1)`, compatibly with all operators that the projection intertwines. -/
theorem exists_homologyEquiv_posModelD (T : TwistedAction M σ) (lab : Fin (m + 1) → ι) :
    ∃ e : OperatorHomology (T.posModelD lab) ≃ₗ[k] T.LabelledHomology lab,
      (∀ a j b : ℤ, (yHomologyPiece (T.posModelD lab) a j b).map e.toLinearMap =
        T.labelledPiece lab (a + 1) (j + 0) (b + -1)) ∧
      ∀ (P : Module.End k (MvPolynomial ι k ⊗[k] M.posModel.HochschildTotal Finset.univ))
        (P' : Module.End k (MvPolynomial ι k ⊗[k] M.HochschildTotal Finset.univ)),
        LinearMap.lTensor (MvPolynomial ι k) M.posRetract ∘ₗ P =
            P' ∘ₗ LinearMap.lTensor (MvPolynomial ι k) M.posRetract →
        ∀ (h : Commute (T.posModelD lab) P) (h' : Commute (T.labelledD lab) P'),
          e.toLinearMap ∘ₗ OperatorHomology.act _ h =
            OperatorHomology.act _ h' ∘ₗ e.toLinearMap := by
  have h0 := exists_yEquiv_of_retraction (ι := ι) lab 1 0 (-1)
    (M.posModel.hochschildDifferential Finset.univ)
    (fun i => M.posModel.hochschildEnd Finset.univ (T.posModelXi i))
    (-M.hochschildDifferential Finset.univ) (fun i => -T.hochschildXi Finset.univ i)
    M.posRetract M.posSection M.posHomotopy
    (by rw [LinearMap.neg_comp, posRetract_comp_differential])
    (fun i => by
      rw [hochschildEnd_posModelXi, posRetract_comp_posOperator, neg_one_smul, LinearMap.neg_comp]
      rfl)
    (by rw [LinearMap.comp_neg, differential_comp_posSection])
    (fun i => by
      rw [hochschildEnd_posModelXi, posOperator_comp_posSection, neg_one_smul, LinearMap.comp_neg]
      rfl)
    M.posRetract_comp_posSection M.posSection_comp_posRetract_sub
    (fun i => by
      rw [hochschildEnd_posModelXi, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        posHomotopy_comp_posOperator, neg_one_smul, add_neg_cancel])
    (fun _ _ _ _ => M.posRetract_mem) (fun _ _ _ _ => M.posSection_mem)
  rw [extensionDifferential_neg] at h0
  obtain ⟨e, hp, -, hn⟩ := h0
  exact ⟨e.trans (OperatorHomology.negEquiv _),
    fun x y z => map_trans_of_map (hp x y z) (map_negEquiv_yHomologyPiece _ _ _ _),
    fun P P' hP h h' => trans_comp_of_intertwine (hn P P' hP h h'.neg_left)
      (OperatorHomology.negEquiv_comp_act _ _ h'.neg_left h')⟩

/-- The homology of the model of a negative stabilisation is that of the old word, with the
tridegree shifted by `(3, -1, 0)`, compatibly with all operators that the projection intertwines. -/
theorem exists_homologyEquiv_negModelD (T : TwistedAction M σ) (lab : Fin (m + 1) → ι) :
    ∃ e : OperatorHomology (T.negModelD lab) ≃ₗ[k] T.LabelledHomology lab,
      (∀ a j b : ℤ, (yHomologyPiece (T.negModelD lab) a j b).map e.toLinearMap =
        T.labelledPiece lab (a + 3) (j + -1) (b + 0)) ∧
      ∀ (P : Module.End k (MvPolynomial ι k ⊗[k] M.negModel.HochschildTotal Finset.univ))
        (P' : Module.End k (MvPolynomial ι k ⊗[k] M.HochschildTotal Finset.univ)),
        LinearMap.lTensor (MvPolynomial ι k) M.negRetract ∘ₗ P =
            P' ∘ₗ LinearMap.lTensor (MvPolynomial ι k) M.negRetract →
        ∀ (h : Commute (T.negModelD lab) P) (h' : Commute (T.labelledD lab) P'),
          e.toLinearMap ∘ₗ OperatorHomology.act _ h =
            OperatorHomology.act _ h' ∘ₗ e.toLinearMap := by
  obtain ⟨e, hp, -, hn⟩ := exists_yEquiv_of_retraction (ι := ι) lab 3 (-1) 0
    (M.negModel.hochschildDifferential Finset.univ)
    (fun i => M.negModel.hochschildEnd Finset.univ (T.negModelXi i))
    (M.hochschildDifferential Finset.univ) (T.hochschildXi Finset.univ)
    M.negRetract M.negSection M.negHomotopy
    M.negRetract_comp_differential.symm
    (fun i => (M.negRetract_comp_negOperator ⟨T.ξ i, T.xi_mem_biCentralizer i⟩ (-1)).symm)
    M.differential_comp_negSection
    (fun i => M.negOperator_comp_negSection ⟨T.ξ i, T.xi_mem_biCentralizer i⟩ (-1))
    M.negRetract_comp_negSection M.negSection_comp_negRetract_sub
    (fun i => by
      rw [hochschildEnd_negModelXi, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← smul_negHomotopy_comp_negOperator, neg_one_smul, neg_add_cancel])
    (fun _ _ _ _ => M.negRetract_mem) (fun _ _ _ _ => M.negSection_mem)
  exact ⟨e, hp, hn⟩

/-- The labelled homology of the model of a positive stabilisation is that of the old word, with
the tridegree shifted by `(1, 0, -1)`; the new strand acts as the last of the old ones. -/
theorem exists_labelledEquiv_posModelD (T : TwistedAction M σ) (lab : Fin (m + 1) → ι) :
    let p : Fin (m + 1 + 1) → Fin (m + 1) := Fin.lastCases (Fin.last m) id
    ∃ e : OperatorHomology (T.posModelD lab) ≃ₗ[k] T.LabelledHomology lab,
      (∀ a j b : ℤ, (yHomologyPiece (T.posModelD lab) a j b).map e.toLinearMap =
        T.labelledPiece lab (a + 1) (j + 0) (b + -1)) ∧
      (∀ c, e.toLinearMap ∘ₗ
          OperatorHomology.act _ (M.posModel.commute_familyD_coeffMulX lab T.posModelXi c) =
        T.labelledY lab c ∘ₗ e.toLinearMap) ∧
      ∀ i, e.toLinearMap ∘ₗ
          OperatorHomology.act _ (M.posModel.commute_familyD_x lab T.posModelXi i) =
          T.labelledX lab (p i) ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ
            OperatorHomology.act _ (M.posModel.commute_familyD_wedge lab T.posModelXi i) =
          T.labelledTheta lab (p i) ∘ₗ e.toLinearMap := by
  intro p
  obtain ⟨e, hp, hn⟩ := T.exists_homologyEquiv_posModelD lab
  refine ⟨e, hp, fun c => hn _ _ (TensorProduct.ext' fun _ _ => rfl) _ _,
    fun i => ⟨hn _ _ (lTensor_comp_scalarEnd ?_) _ _, hn _ _ (lTensor_comp_scalarEnd ?_) _ _⟩⟩
  · induction i using Fin.lastCases with
    | last => simpa [p] using M.posRetract_comp_hochschildX_last
    | cast q => simpa [p] using M.posRetract_comp_hochschildX_castSucc q
  · induction i using Fin.lastCases with
    | last => simpa [p] using M.posRetract_comp_hochschildWedge_last
    | cast q => simpa [p] using M.posRetract_comp_hochschildWedge_castSucc q

/-- The labelled homology of the model of a negative stabilisation is that of the old word, with
the tridegree shifted by `(3, -1, 0)`; the new strand acts as the last of the old ones. -/
theorem exists_labelledEquiv_negModelD (T : TwistedAction M σ) (lab : Fin (m + 1) → ι) :
    let p : Fin (m + 1 + 1) → Fin (m + 1) := Fin.lastCases (Fin.last m) id
    ∃ e : OperatorHomology (T.negModelD lab) ≃ₗ[k] T.LabelledHomology lab,
      (∀ a j b : ℤ, (yHomologyPiece (T.negModelD lab) a j b).map e.toLinearMap =
        T.labelledPiece lab (a + 3) (j + -1) (b + 0)) ∧
      (∀ c, e.toLinearMap ∘ₗ
          OperatorHomology.act _ (M.negModel.commute_familyD_coeffMulX lab T.negModelXi c) =
        T.labelledY lab c ∘ₗ e.toLinearMap) ∧
      ∀ i, e.toLinearMap ∘ₗ
          OperatorHomology.act _ (M.negModel.commute_familyD_x lab T.negModelXi i) =
          T.labelledX lab (p i) ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ
            OperatorHomology.act _ (M.negModel.commute_familyD_wedge lab T.negModelXi i) =
          T.labelledTheta lab (p i) ∘ₗ e.toLinearMap := by
  intro p
  obtain ⟨e, hp, hn⟩ := T.exists_homologyEquiv_negModelD lab
  refine ⟨e, hp, fun c => hn _ _ (TensorProduct.ext' fun _ _ => rfl) _ _,
    fun i => ⟨hn _ _ (lTensor_comp_scalarEnd ?_) _ _, hn _ _ (lTensor_comp_scalarEnd ?_) _ _⟩⟩
  · induction i using Fin.lastCases with
    | last => simpa [p] using M.negRetract_comp_hochschildX_last
    | cast q => simpa [p] using M.negRetract_comp_hochschildX_castSucc q
  · induction i using Fin.lastCases with
    | last => simpa [p] using M.negRetract_comp_hochschildWedge_last
    | cast q => simpa [p] using M.negRetract_comp_hochschildWedge_castSucc q

end TwistedAction

/-- A complex whose homology is that of `M`, the new strand acting as the last of the old ones. -/
theorem TotalRel.of_stabilisation {m : ℕ} {W Z : BimoduleComplex k (m + 1 + 1)}
    {M : BimoduleComplex k (m + 1)} {lab : Fin (m + 1) → ι} {lab' : Fin (m + 1 + 1) → ι}
    (h1 : ∀ i : Fin (m + 1), lab' i.castSucc = lab i)
    (h2 : lab' (Fin.last (m + 1)) = lab (Fin.last m)) {Δa Δj Δb : ℤ} (h : HtpyEquiv W Z)
    (e : Z.TotalHomology ≃ₗ[k] M.TotalHomology)
    (hp : ∀ a j b : ℤ, (Z.totalPiece a j b).map e.toLinearMap =
      M.totalPiece (a + Δa) (j + Δj) (b + Δb))
    (hs : ∀ i, e.toLinearMap ∘ₗ Z.totalX i =
        M.totalX ((Fin.lastCases (Fin.last m) id : Fin (m + 1 + 1) → Fin (m + 1)) i) ∘ₗ
          e.toLinearMap ∧
      e.toLinearMap ∘ₗ Z.totalTheta i =
        M.totalTheta ((Fin.lastCases (Fin.last m) id : Fin (m + 1 + 1) → Fin (m + 1)) i) ∘ₗ
          e.toLinearMap) :
    TotalRel W M lab' lab Δa Δj Δb := by
  have hl : ∀ i, lab' i =
      lab ((Fin.lastCases (Fin.last m) id : Fin (m + 1 + 1) → Fin (m + 1)) i) := fun i => by
    induction i using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using h2
    | cast q => simpa only [Fin.lastCases_castSucc, id] using h1 q
  simpa only [zero_add] using (TotalRel.of_htpyEquiv lab' h).trans
    (TotalRel.of_partner e hp _ (fun i => ⟨i.castSucc, by simp⟩) hl hs)

/-- Two homologies connected through a third one, in which every strand has a partner, give
related words. -/
theorem yifiedRel_of_partners {m : ℕ} {w' : List (Fin (m + 1 + 1 - 1) × Bool)}
    {w : List (Fin (m + 1 - 1) × Bool)} {lab : Fin (m + 1) → ι} {lab' : Fin (m + 1 + 1) → ι}
    (h1 : ∀ i : Fin (m + 1), lab' i.castSucc = lab i)
    (h2 : lab' (Fin.last (m + 1)) = lab (Fin.last m)) {Δa Δj Δb : ℤ}
    (e : (rouquierAction k (m + 1 + 1) w').LabelledHomology lab' ≃ₗ[k]
      (rouquierAction k (m + 1) w).LabelledHomology lab)
    (hp : ∀ a j b : ℤ, ((rouquierAction k (m + 1 + 1) w').labelledPiece lab' a j b).map
      e.toLinearMap = (rouquierAction k (m + 1) w).labelledPiece lab (a + Δa) (j + Δj) (b + Δb))
    (hy : ∀ c, e.toLinearMap ∘ₗ (rouquierAction k (m + 1 + 1) w').labelledY lab' c =
      (rouquierAction k (m + 1) w).labelledY lab c ∘ₗ e.toLinearMap)
    (hs : ∀ i, e.toLinearMap ∘ₗ (rouquierAction k (m + 1 + 1) w').labelledX lab' i =
        (rouquierAction k (m + 1) w).labelledX lab
          ((Fin.lastCases (Fin.last m) id : Fin (m + 1 + 1) → Fin (m + 1)) i) ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ (rouquierAction k (m + 1 + 1) w').labelledTheta lab' i =
        (rouquierAction k (m + 1) w).labelledTheta lab
          ((Fin.lastCases (Fin.last m) id : Fin (m + 1 + 1) → Fin (m + 1)) i) ∘ₗ e.toLinearMap)
    (hH : ∀ a j b : ℤ, Nonempty (HHH (rouquierEH k (m + 1 + 1) w') a j b ≃ₗ[k]
      HHH (rouquierEH k (m + 1) w) (a + Δa) (j + Δj) (b + Δb)))
    (hT : TotalRel (rouquierEH k (m + 1 + 1) w') (rouquierEH k (m + 1) w) lab' lab Δa Δj Δb) :
    YifiedRel k (⟨m + 1 + 1, w', lab'⟩ :
      (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) ⟨m + 1, w, lab⟩ := by
  refine ⟨Δa, Δj, Δb, e, hp, hy, fun i => ⟨_, ?_, hs i⟩, fun i' => ⟨i'.castSucc, h1 i', ?_⟩, hH,
    hT⟩
  · induction i using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using h2
    | cast q => simpa only [Fin.lastCases_castSucc, id] using h1 q
  · simpa using hs i'.castSucc

/-- A positive stabilisation preserves the relation. -/
theorem yifiedRel_posStabilisedWord [Fintype ι] [DecidableEq ι] {m : ℕ}
    (w : List (Fin (m + 1 - 1) × Bool)) {lab : Fin (m + 1) → ι}
    {lab' : Fin (m + 1 + 1) → ι} (h1 : ∀ i : Fin (m + 1), lab' i.castSucc = lab i)
    (h2 : lab' (Fin.last (m + 1)) = lab (Fin.last m)) :
    YifiedRel k (⟨m + 1 + 1, stabilisedWord m true w, lab'⟩ :
      (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) ⟨m + 1, w, lab⟩ := by
  obtain ⟨he, e₁, hp₁, hy₁, hs₁⟩ := exists_labelledEquiv_posModel (k := k) w lab lab' h1 h2
  obtain ⟨e₂, hp₂, hy₂, hs₂⟩ :=
    (rouquierAction k (m + 1) w).exists_labelledEquiv_posModelD lab
  obtain ⟨e₃, hp₃, hs₃⟩ := (rouquierEH k (m + 1) w).exists_totalEquiv_posModel
  refine yifiedRel_of_partners (Δa := 1) (Δj := 0) (Δb := -1) h1 h2 (e₁.trans e₂)
    (fun a j b => ?_) (fun c => trans_comp_of_intertwine (hy₁ c) (hy₂ c))
    (fun i => ⟨trans_comp_of_intertwine (hs₁ i).1 (hs₂ i).1,
      trans_comp_of_intertwine (hs₁ i).2 (hs₂ i).2⟩) (fun a j b => ?_)
    (.of_stabilisation h1 h2 he e₃ hp₃ hs₃)
  · exact map_trans_of_map (hp₁ a j b) (hp₂ a j b)
  · obtain ⟨f₁⟩ := he.homotopyEquivalent.nonempty_linearEquiv_HHH a j b
    obtain ⟨f₂⟩ := HHH.nonempty_linearEquiv_Fp_extend (rouquierEH k (m + 1) w) a j b
    rw [add_zero, ← sub_eq_add_neg]
    exact ⟨f₁.trans f₂⟩

/-- A negative stabilisation preserves the relation. -/
theorem yifiedRel_negStabilisedWord [Fintype ι] [DecidableEq ι] {m : ℕ}
    (w : List (Fin (m + 1 - 1) × Bool)) {lab : Fin (m + 1) → ι}
    {lab' : Fin (m + 1 + 1) → ι} (h1 : ∀ i : Fin (m + 1), lab' i.castSucc = lab i)
    (h2 : lab' (Fin.last (m + 1)) = lab (Fin.last m)) :
    YifiedRel k (⟨m + 1 + 1, stabilisedWord m false w, lab'⟩ :
      (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) ⟨m + 1, w, lab⟩ := by
  obtain ⟨he, e₁, hp₁, hy₁, hs₁⟩ := exists_labelledEquiv_negModel (k := k) w lab lab' h1 h2
  obtain ⟨e₂, hp₂, hy₂, hs₂⟩ :=
    (rouquierAction k (m + 1) w).exists_labelledEquiv_negModelD lab
  obtain ⟨e₃, hp₃, hs₃⟩ := (rouquierEH k (m + 1) w).exists_totalEquiv_negModel
  refine yifiedRel_of_partners (Δa := 3) (Δj := -1) (Δb := 0) h1 h2 (e₁.trans e₂)
    (fun a j b => ?_) (fun c => trans_comp_of_intertwine (hy₁ c) (hy₂ c))
    (fun i => ⟨trans_comp_of_intertwine (hs₁ i).1 (hs₂ i).1,
      trans_comp_of_intertwine (hs₁ i).2 (hs₂ i).2⟩) (fun a j b => ?_)
    (.of_stabilisation h1 h2 he e₃ hp₃ hs₃)
  · exact map_trans_of_map (hp₁ a j b) (hp₂ a j b)
  · obtain ⟨f₁⟩ := he.homotopyEquivalent.nonempty_linearEquiv_HHH a j b
    obtain ⟨f₂⟩ := HHH.nonempty_linearEquiv_Fm_extend (rouquierEH k (m + 1) w) a j b
    rw [add_zero, ← sub_eq_add_neg]
    exact ⟨f₁.trans f₂⟩

/-- Stabilisation preserves the relation that y-ified homology respects. -/
theorem yifiedRel_stabilisation (k : Type) [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hn : 0 < n) (w : List (Fin (n - 1) × Bool)) (e : Bool)
    (lab : Fin n → ι) (lab' : Fin (n + 1) → ι)
    (_hlab : ∀ i, lab (Braid.strandPerm w i) = lab i) (h1 : ∀ i : Fin n, lab' i.castSucc = lab i)
    (h2 : lab' (Fin.last n) = lab ⟨n - 1, by omega⟩) :
    YifiedRel k (⟨n + 1, ((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), e) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2), lab'⟩ :
        (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) ⟨n, w, lab⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2' : lab' (Fin.last (m + 1)) = lab (Fin.last m) :=
    h2.trans (congrArg lab (Fin.ext (by simp)))
  cases e with
  | true => exact yifiedRel_posStabilisedWord w h1 h2'
  | false => exact yifiedRel_negStabilisedWord w h1 h2'

end Soergel
