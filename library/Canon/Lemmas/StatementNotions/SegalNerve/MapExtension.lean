/-
Maps of strings of arrows from their values at successive vertices.
-/
import Canon.Lemmas.StatementNotions.SegalNerve.Faces
import Canon.Lemmas.StatementNotions.SegalNerve.Maps
import Canon.Lemmas.StatementNotions.SegalTricategory.Pairing

/-!
# Maps of strings of arrows from their values at successive vertices

Let `S` and `S'` be coherent strings of arrows on the same vertices. Then there is a string over
`S'` with the constraints of `S` and with given 2-morphisms between the arrows from each vertex to
the next one. It is constructed by induction, with a new first vertex in each step.

* `StatementNotions.SegalTricategory.ArrowString.exists_over`: the theorem.
-/

universe w v u u₀

noncomputable section

open CategoryTheory Bicategory AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

section Vertices

variable {n : ℕ}

/-- Functions on the vertices that come after a vertex which is not the first one. -/
def succElim {i : Fin n} {P : ∀ j : Fin (n + 1), i.succ ≤ j → Sort*}
    (s : ∀ (j : Fin n) (ij : i ≤ j), P j.succ (Fin.succ_le_succ_iff.2 ij)) : ∀ j ij, P j ij :=
  Fin.cases (fun h => absurd h (Fin.not_le.2 (Fin.succ_pos i)))
    fun j ij => s j (Fin.succ_le_succ_iff.1 ij)

/-- Functions on the pairs of vertices, from their values at the first vertex and at the others. -/
def pairElim {P : ∀ i j : Fin (n + 1), i ≤ j → Sort*} (z : ∀ j, P 0 j (Fin.zero_le j))
    (s : ∀ (i j : Fin n) (ij : i ≤ j), P i.succ j.succ (Fin.succ_le_succ_iff.2 ij)) :
    ∀ i j ij, P i j ij :=
  Fin.cases (fun j _ => z j) fun i => succElim (s i)

/-- Functions on the triples of vertices, from their values at the first vertex and at the
others. -/
def tripleElim {P : ∀ i j k : Fin (n + 1), i ≤ j → j ≤ k → Sort*}
    (z : ∀ j k jk, P 0 j k (Fin.zero_le j) jk)
    (s : ∀ (i j k : Fin n) (ij : i ≤ j) (jk : j ≤ k), P i.succ j.succ k.succ
      (Fin.succ_le_succ_iff.2 ij) (Fin.succ_le_succ_iff.2 jk)) : ∀ i j k ij jk, P i j k ij jk :=
  Fin.cases (fun j k _ jk => z j k jk) fun i => fun j k ij jk =>
    succElim (P := fun j ij => ∀ k jk, P i.succ j k ij jk)
      (fun j ij => succElim (s i j · ij)) j ij k jk

end Vertices

namespace ArrowString

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {n : ℕ} {v : Fin (n + 1) → 𝒯.Obj}
  {S S' : ArrowString 𝒯.associator 𝒯.leftUnitor 𝒯.rightUnitor v}

/-- The restriction of a coherent string is coherent. -/
theorem Coherent.comap (hS : S.Coherent) {m : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) :
    (S.comap θ).Coherent where
  pentagonator _ _ _ _ _ _ _ _ _ _ _ _ := hS.pentagonator _ _ _ _ _ _ _ _
  middleUnit _ _ _ _ _ _ := hS.middleUnit _ _ _ _
  leftUnit _ _ _ _ _ _ := hS.leftUnit _ _ _ _

/-- There is a comparison of composites with an identity for which the comparisons with the left
unitor lie over each other. -/
theorem exists_leftPush {i j : Fin (n + 1)} (ij : i ≤ j) {q : S.arr i i le_rfl ⟶ S'.arr i i le_rfl}
    (p : S.arr i j ij ⟶ S'.arr i j ij) (y : S.ι i ≫ q ≅ S'.ι i) :
    ∃ n : S.χ le_rfl ij ≫ p ≅ S'.fold le_rfl ij q p, LeftPush (S.γ ij) (S'.γ ij) y n := by
  obtain ⟨n, hn⟩ := TriangleComm.exists_right
    (isEquivalence_compHom 𝒯.comp (S.isEquivalence_ι i) (IsEquivalence.id _))
    (leftTri 𝒯.leftUnitor (S'.γ ij) p) (tensorTri (S'.χ le_rfl ij) y (λ_ p)) (S.γ ij).symm
  exact ⟨n, leftPush_iff.2 hn.inv⟩

/-- There is a comparison of composites for which the comparisons with the associator lie over each
other. -/
theorem exists_assocPush {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)
    {p₀₁ : S.arr i j ij ⟶ S'.arr i j ij} {p₁₂ : S.arr j k jk ⟶ S'.arr j k jk}
    {p₂₃ : S.arr k l kl ⟶ S'.arr k l kl}
    {p₀₂ : S.arr i k (ij.trans jk) ⟶ S'.arr i k (ij.trans jk)}
    {p₁₃ : S.arr j l (jk.trans kl) ⟶ S'.arr j l (jk.trans kl)}
    {p₀₃ : S.arr i l (ij.trans (jk.trans kl)) ⟶ S'.arr i l (ij.trans (jk.trans kl))}
    (n₀₁₂ : S.χ ij jk ≫ p₀₂ ≅ S'.fold ij jk p₀₁ p₁₂)
    (n₀₁₃ : S.χ ij (jk.trans kl) ≫ p₀₃ ≅ S'.fold ij (jk.trans kl) p₀₁ p₁₃)
    (n₁₂₃ : S.χ jk kl ≫ p₁₃ ≅ S'.fold jk kl p₁₂ p₂₃) :
    ∃ n₀₂₃ : S.χ (ij.trans jk) kl ≫ p₀₃ ≅ S'.fold (ij.trans jk) kl p₀₂ p₂₃,
      AssocPush (S.ω ij jk kl) (S'.ω ij jk kl) n₀₁₂ n₀₂₃ n₁₂₃ n₀₁₃ := by
  obtain ⟨n, hn⟩ := TriangleComm.exists_right
    (isEquivalence_compHom 𝒯.comp (S.isEquivalence_χ ij jk) (IsEquivalence.id _))
    (compTri (S'.assoc ij jk kl p₀₁ p₁₂ p₂₃)
      (compTri (tensorTri (S'.χ ij (jk.trans kl)) (λ_ p₀₁) n₁₂₃) n₀₁₃))
    (tensorTri (S'.χ (ij.trans jk) kl) n₀₁₂ (λ_ p₂₃)) (S.ω ij jk kl)
  exact ⟨n, assocPush_iff.2 hn⟩

/-- A 2-morphism is given by its composite with an identity. -/
theorem nonempty_iso_of_unit {i j : Fin (n + 1)} (ij : i ≤ j)
    {p p' : S.arr i j ij ⟶ S'.arr i j ij} {q : S.arr j j le_rfl ⟶ S'.arr j j le_rfl}
    (y : S.ι j ≫ q ≅ S'.ι j) (n : S.χ ij le_rfl ≫ p' ≅ S'.fold ij le_rfl p q) :
    Nonempty (p' ≅ p) := by
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := isEquivalence_hom_app (𝒯.rightUnitor (v i) (v j)) (S.arr i j ij)
  exact ⟨(whiskerLeftIsoEquiv η ε p' p).symm (whiskerRightIso (S.δ ij).symm p' ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ n ≪≫ tensorTri (S'.χ ij le_rfl) (λ_ p) y ≪≫
      (rightTri 𝒯.rightUnitor (S'.δ ij) p).symm)⟩

/-- A string over another one, from its 2-morphisms at the first vertex and at the other ones. -/
theorem exists_over_cons (hS : S.Coherent) (hS' : S'.Coherent)
    (row : ∀ j : Fin (n + 1), S.arr 0 j (Fin.zero_le j) ⟶ S'.arr 0 j (Fin.zero_le j))
    (app : ∀ (i j : Fin n) (ij : i ≤ j), S.arr i.succ j.succ (Fin.succ_le_succ_iff.2 ij) ⟶
      S'.arr i.succ j.succ (Fin.succ_le_succ_iff.2 ij))
    (ι₀ : S.ι 0 ≫ row 0 ≅ S'.ι 0) (ι : ∀ i : Fin n, S.ι i.succ ≫ app i i le_rfl ≅ S'.ι i.succ)
    (τ : ∀ (j k : Fin n) (jk : j ≤ k),
      S.χ (Fin.zero_le j.succ) (Fin.succ_le_succ_iff.2 jk) ≫ row k.succ ≅
        S'.fold (Fin.zero_le j.succ) (Fin.succ_le_succ_iff.2 jk) (row j.succ) (app j k jk))
    (χ : ∀ (i j k : Fin n) (ij : i ≤ j) (jk : j ≤ k),
      S.χ (Fin.succ_le_succ_iff.2 ij) (Fin.succ_le_succ_iff.2 jk) ≫ app i k (ij.trans jk) ≅
        S'.fold (Fin.succ_le_succ_iff.2 ij) (Fin.succ_le_succ_iff.2 jk) (app i j ij) (app j k jk))
    (hτ : ∀ (j k l : Fin n) (jk : j ≤ k) (kl : k ≤ l), AssocPush
      (S.ω (Fin.zero_le j.succ) (Fin.succ_le_succ_iff.2 jk) (Fin.succ_le_succ_iff.2 kl))
      (S'.ω (Fin.zero_le j.succ) (Fin.succ_le_succ_iff.2 jk) (Fin.succ_le_succ_iff.2 kl))
      (τ j k jk) (τ k l kl) (χ j k l jk kl) (τ j l (jk.trans kl)))
    (hχ : ∀ (i j k l : Fin n) (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l), AssocPush
      (S.ω (Fin.succ_le_succ_iff.2 ij) (Fin.succ_le_succ_iff.2 jk) (Fin.succ_le_succ_iff.2 kl))
      (S'.ω (Fin.succ_le_succ_iff.2 ij) (Fin.succ_le_succ_iff.2 jk) (Fin.succ_le_succ_iff.2 kl))
      (χ i j k ij jk) (χ i k l (ij.trans jk) kl) (χ j k l jk kl) (χ i j l ij (jk.trans kl)))
    (hι : ∀ (i j : Fin n) (ij : i ≤ j), LeftPush (S.γ (Fin.succ_le_succ_iff.2 ij))
      (S'.γ (Fin.succ_le_succ_iff.2 ij)) (ι i) (χ i i j le_rfl ij)) :
    ∃ M : Over S S', (∀ j, M.app (Fin.zero_le j) = row j) ∧
      ∀ (i j : Fin n) (ij : i ≤ j), M.app (Fin.succ_le_succ_iff.2 ij) = app i j ij := by
  choose τ₀ hτ₀ using fun k => exists_leftPush (S := S) (S' := S') (Fin.zero_le k) (row k) ι₀
  let a {i j : Fin (n + 1)} (ij : i ≤ j) : S.arr i j ij ⟶ S'.arr i j ij :=
    pairElim (P := fun i j ij => S.arr i j ij ⟶ S'.arr i j ij) row app i j ij
  let X {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
      S.χ ij jk ≫ a (ij.trans jk) ≅ S'.fold ij jk (a ij) (a jk) :=
    tripleElim (P := fun i j k ij jk => S.χ ij jk ≫ a (ij.trans jk) ≅ S'.fold ij jk (a ij) (a jk))
      (pairElim (P := fun j k jk => S.χ (Fin.zero_le j) jk ≫ a (Fin.zero_le k) ≅
        S'.fold (Fin.zero_le j) jk (a (Fin.zero_le j)) (a jk)) τ₀ τ) χ i j k ij jk
  let Y (i : Fin (n + 1)) : S.ι i ≫ a (le_refl i) ≅ S'.ι i :=
    Fin.cases (motive := fun i => S.ι i ≫ a (le_refl i) ≅ S'.ι i) ι₀ ι i
  have hY {i j : Fin (n + 1)} (ij : i ≤ j) : LeftPush (S.γ ij) (S'.γ ij) (Y i) (X le_rfl ij) :=
    pairElim (P := fun i j ij => LeftPush (S.γ ij) (S'.γ ij) (Y i) (X le_rfl ij)) hτ₀ hι i j ij
  have hX {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) :
      AssocPush (S.ω ij jk kl) (S'.ω ij jk kl) (X ij jk) (X (ij.trans jk) kl) (X jk kl)
        (X ij (jk.trans kl)) :=
    tripleElim (P := fun i j k ij jk => ∀ (l : Fin (n + 1)) (kl : k ≤ l), AssocPush (S.ω ij jk kl)
        (S'.ω ij jk kl) (X ij jk) (X (ij.trans jk) kl) (X jk kl) (X ij (jk.trans kl)))
      (pairElim (P := fun j k jk => ∀ (l : Fin (n + 1)) (kl : k ≤ l), AssocPush
          (S.ω (Fin.zero_le j) jk kl) (S'.ω (Fin.zero_le j) jk kl) (X (Fin.zero_le j) jk)
          (X (Fin.zero_le k) kl) (X jk kl) (X (Fin.zero_le j) (jk.trans kl)))
        (fun k l kl => assocPush_of_leftUnit S S' (Fin.zero_le k) kl hS.leftUnit hS'.leftUnit
          (hY (Fin.zero_le k)) (hY (Fin.zero_le l)))
        fun j k jk => succElim (hτ j k · jk))
      (fun i j k ij jk => succElim (hχ i j k · ij jk)) i j k ij jk l kl
  exact ⟨{  app := a
            χ := X
            ι := Y
            ω := fun ij jk kl => assocPush_iff.1 (hX ij jk kl)
            γ := fun ij => leftPush_iff.1 (hY ij)
            δ := fun ij => right_triangleComm_of_middleUnit S S' ij hS.middleUnit hS'.middleUnit
              (hX ij le_rfl le_rfl) (hY le_rfl) }, fun _ => rfl, fun _ _ _ => rfl⟩

/-- There is a string over another one with given 2-morphisms between the arrows from each vertex to
the next one. -/
theorem exists_over (hS : S.Coherent) (hS' : S'.Coherent)
    (f : ∀ i : Fin n, S.arr i.castSucc i.succ i.castSucc_le_succ ⟶
      S'.arr i.castSucc i.succ i.castSucc_le_succ) :
    ∃ M : Over S S', ∀ i, Nonempty (M.app (Fin.castSucc_le_succ i) ≅ f i) := by
  induction n with
  | zero =>
    obtain ⟨a₀, ⟨ι₀⟩⟩ := (S.isEquivalence_ι 0).exists_comp_iso (S'.ι 0)
    obtain ⟨M, -⟩ := exists_over_cons hS hS' (Fin.cases (motive := fun j =>
        S.arr 0 j (Fin.zero_le j) ⟶ S'.arr 0 j (Fin.zero_le j)) a₀ fun j => j.elim0)
      (fun i => i.elim0) ι₀ (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    exact ⟨M, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a₀, ⟨ι₀⟩⟩ := (S.isEquivalence_ι 0).exists_comp_iso (S'.ι 0)
    let θ : Fin (n + 1) →o Fin (n + 2) := ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.2 h⟩
    obtain ⟨M, hM⟩ := ih (v := v ∘ θ) (S := S.comap θ) (S' := S'.comap θ) (hS.comap θ) (hS'.comap θ)
      fun i => f i.succ
    have h₀₁ : (0 : Fin (n + 2)) ≤ Fin.succ 0 := Fin.zero_le _
    have h₁ (j : Fin (n + 1)) : (Fin.succ 0 : Fin (n + 2)) ≤ j.succ :=
      Fin.succ_le_succ_iff.2 (Fin.zero_le j)
    let g : S.arr 0 (Fin.succ 0) h₀₁ ⟶ S'.arr 0 (Fin.succ 0) h₀₁ := f 0
    choose a σ using fun j : Fin (n + 1) => (S.isEquivalence_χ h₀₁ (h₁ j)).exists_comp_iso
      (S'.fold h₀₁ (h₁ j) g (M.app (Fin.zero_le j)))
    choose τ hτ using fun (j k : Fin (n + 1)) (jk : j ≤ k) => exists_assocPush (S := S) (S' := S')
      h₀₁ (h₁ j) (Fin.succ_le_succ_iff.2 jk) (σ j).some (σ k).some (M.χ (Fin.zero_le j) jk)
    obtain ⟨N, hN₀, hN⟩ := exists_over_cons hS hS' (Fin.cases (motive := fun j =>
        S.arr 0 j (Fin.zero_le j) ⟶ S'.arr 0 j (Fin.zero_le j)) a₀ a)
      (fun i j ij => M.app ij) ι₀ (fun i => M.ι i) τ (fun i j k ij jk => M.χ ij jk)
      (fun j k l jk kl => assocPush_of_pentagon S S' h₀₁ (h₁ j) (Fin.succ_le_succ_iff.2 jk)
        (Fin.succ_le_succ_iff.2 kl) hS.pentagonator hS'.pentagonator (hτ j k jk)
        (hτ j l (jk.trans kl)) (hτ k l kl) (assocPush_iff.2 (M.ω (Fin.zero_le j) jk kl)))
      (fun i j k l ij jk kl => assocPush_iff.2 (M.ω ij jk kl))
      (fun i j ij => leftPush_iff.2 (M.γ ij))
    refine ⟨N, Fin.cases ?_ fun i => ?_⟩
    · exact (nonempty_iso_of_unit h₀₁ (M.ι 0) (σ 0).some).map fun e => eqToIso (hN₀ _) ≪≫ e
    · exact (hM i).map fun e => eqToIso (hN i.castSucc i.succ i.castSucc_le_succ) ≪≫ e

end ArrowString

end StatementNotions.SegalTricategory
