import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Steps

/-!
# Peak reduction

Diagrams on finitely many points that are joined by steps are joined by steps that never rise
above both of them in complexity. In particular planar diagrams that are joined by virtual steps
are joined by planar ones.
-/

noncomputable section

open Function Relation

namespace Canon.PairedPoints

variable {P : Type} [DecidableEq P] [Finite P] {τ : Equiv.Perm P}

/-- A diagram on a level stretch: it has flat labels of the group of a top one, and a trail leads
to it from a lower diagram. -/
def OnLevel (τ : Equiv.Perm P) (A₀ A₁ X : PairedPoints P) : Prop :=
  ∃ γ₀ γ : P → A₁.FaceGroup τ, X.IsFlat τ (gaugeLabel τ (A₁.faceLabel τ) γ) ∧
    (X, γ) ∈ fitSet τ (A₁.faceLabel τ) A₁ ∧ (A₀, γ₀) ∈ fitSet τ (A₁.faceLabel τ) A₁ ∧
    Trail τ (A₁.faceLabel τ) (fitSet τ (A₁.faceLabel τ) A₁) (A₀, γ₀) (X, γ)

omit [DecidableEq P] [Finite P] in
/-- A pairing fits all diagrams that fit whatever fits the top one. -/
lemma exists_fits_fitSet (A₁ : PairedPoints P) (Ω : Type) [MulAction (A₁.FaceGroup τ) Ω] :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (Φ : A₁.FaceGroup τ → Ω → A)
      (B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ), IsActionCocycle Φ ∧ ∀ t ∈ fitSet τ (A₁.faceLabel τ) A₁,
        t.1.Fits τ (gaugeLabel τ (A₁.faceLabel τ) t.2) Φ B := by
  obtain ⟨A, i, j, Φ, B, hΦ, hB⟩ := exists_fits_faceLabel A₁ τ Ω
  exact ⟨A, i, j, Φ, B, hΦ, fun t ht => ht Ω A Φ B hΦ hB⟩

/-- A peak can be cut off. -/
theorem joinedBelow_of_peak {m : ℕ ×ₗ ℕ} {A B : PairedPoints P} (hA : A.complexity τ < m)
    (hB : B.complexity τ < m)
    (h : ReflTransGen (fun C D => C.Adjacent D τ ∧ C.complexity τ ≤ m ∧ D.complexity τ ≤ m) A B) :
    JoinedBelow τ m A B := by
  suffices ∀ X, ReflTransGen
      (fun C D => C.Adjacent D τ ∧ C.complexity τ ≤ m ∧ D.complexity τ ≤ m) A X →
      (X.complexity τ < m → JoinedBelow τ m A X) ∧
      (X.complexity τ = m → ∃ A₀ A₁, A₀.complexity τ < m ∧ JoinedBelow τ m A A₀ ∧
        OnLevel τ A₀ A₁ X) from (this B h).1 hB
  intro X hX
  induction hX with
  | refl => exact ⟨fun _ => ReflTransGen.refl, fun e => absurd e hA.ne⟩
  | @tail X Y _ hXY ih =>
    obtain ⟨hadj, hXm, hYm⟩ := hXY
    rcases hXm.lt_or_eq with hX | hX
    · refine ⟨fun hY => (ih.1 hX).tail ⟨hadj, hX, hY⟩, fun hY => ?_⟩
      obtain ⟨γ, γ₀, hflat, hfit, hfit₀, ht⟩ :=
        exists_top hadj.symm (hY.symm ▸ hX)
      exact ⟨X, Y, hX, ih.1 hX, γ₀, γ, hflat, hfit, hfit₀, ht⟩
    · obtain ⟨A₀, A₁, hA₀, hjoin, γ₀, γ, hflat, hfit, hfit₀, ht⟩ := ih.2 hX
      refine ⟨fun hY => ?_, fun hY => ?_⟩
      · obtain ⟨γ', hfit', ht'⟩ := exists_descent hflat hfit hadj (hX.symm ▸ hY)
        have hone : ∀ C : PairedPoints P × (P → A₁.FaceGroup τ),
            liftAt C (fun _ => PUnit.unit) = C.1 := fun C => by
          ext p : 2
          · exact C.1.liftKeep_mate_of_eq rfl
          · rfl
          · rfl
        have := Trail.joinedBelow (exists_fits_fitSet A₁) hfit₀ hfit' (ht.trans ht')
          (w := fun _ => PUnit.unit) (fun _ => rfl) (m := m) (by rwa [hone]) (by rwa [hone])
        rw [hone, hone] at this
        exact hjoin.trans this
      · obtain ⟨γ', hflat', hfit', ht'⟩ := exists_level hflat hfit hadj (hY.trans hX.symm)
        exact ⟨A₀, A₁, hA₀, hjoin, γ₀, γ', hflat', hfit', hfit₀, ht.trans ht'⟩

omit [DecidableEq P] [Finite P] in
/-- A path has a highest complexity. -/
lemma exists_max_complexity {r : PairedPoints P → PairedPoints P → Prop} {A B : PairedPoints P}
    (h : ReflTransGen r A B) : ∃ m, ((m = A.complexity τ) ∨ ∃ C D, r C D ∧ m = D.complexity τ) ∧
      ReflTransGen (fun C D => r C D ∧ C.complexity τ ≤ m ∧ D.complexity τ ≤ m) A B := by
  suffices ∃ m, ((m = A.complexity τ) ∨ ∃ C D, r C D ∧ m = D.complexity τ) ∧ B.complexity τ ≤ m ∧
      ReflTransGen (fun C D => r C D ∧ C.complexity τ ≤ m ∧ D.complexity τ ≤ m) A B from
    this.imp fun _ h => ⟨h.1, h.2.2⟩
  induction h with
  | refl => exact ⟨_, Or.inl rfl, le_rfl, ReflTransGen.refl⟩
  | @tail X Y _ hr ih =>
    obtain ⟨m, hm, hXm, hp⟩ := ih
    rcases le_total (Y.complexity τ) m with hle | hle
    · exact ⟨m, hm, hle, hp.tail ⟨hr, hXm, hle⟩⟩
    · refine ⟨_, Or.inr ⟨X, Y, hr, rfl⟩, le_rfl, ReflTransGen.tail ?_ ⟨hr, hXm.trans hle, le_rfl⟩⟩
      exact ReflTransGen.mono (fun _ _ e => ⟨e.1, e.2.1.trans hle, e.2.2.trans hle⟩) _ _ hp

/-- Joined diagrams are joined without rising above both of them. -/
theorem exists_path_complexity_le_max {A B : PairedPoints P}
    (h : ReflTransGen (fun C D => C.Adjacent D τ) A B) :
    ReflTransGen (fun C D => C.Adjacent D τ ∧
      C.complexity τ ≤ max (A.complexity τ) (B.complexity τ) ∧
      D.complexity τ ≤ max (A.complexity τ) (B.complexity τ)) A B := by
  obtain ⟨m, -, hp⟩ := exists_max_complexity (τ := τ) h
  induction m using WellFoundedLT.induction with
  | _ m ih =>
  rcases le_or_gt m (max (A.complexity τ) (B.complexity τ)) with hle | hlt
  · exact ReflTransGen.mono (fun _ _ e => ⟨e.1, e.2.1.trans hle, e.2.2.trans hle⟩) _ _ hp
  · rw [max_lt_iff] at hlt
    obtain ⟨m', hm', hp'⟩ := exists_max_complexity (τ := τ)
      (joinedBelow_of_peak hlt.1 hlt.2 hp)
    refine ih m' ?_ (ReflTransGen.mono (fun _ _ e => ⟨e.1.1, e.2⟩) _ _ hp')
    rcases hm' with rfl | ⟨C, D, hCD, rfl⟩
    exacts [hlt.1, hCD.2.2]

/-- Planar diagrams that are joined by steps are joined by steps through planar diagrams. -/
theorem exists_planar_path {A B : PairedPoints P}
    (h : ReflTransGen (fun C D => C.Adjacent D τ) A B) (hA : A.formRank τ = 0)
    (hB : B.formRank τ = 0) :
    ReflTransGen (fun C D => C.Adjacent D τ ∧ C.formRank τ = 0 ∧ D.formRank τ = 0) A B := by
  have key : ∀ C : PairedPoints P,
      C.complexity τ ≤ max (A.complexity τ) (B.complexity τ) → C.formRank τ = 0 := fun C hC => by
    rcases le_max_iff.1 hC with hC | hC <;>
      rcases Prod.Lex.toLex_le_toLex.1 hC with e | e <;> simp_all
  exact ReflTransGen.mono (fun _ _ e => ⟨e.1, key _ e.2.1, key _ e.2.2⟩) _ _
    (exists_path_complexity_le_max h)

end Canon.PairedPoints
