import Canon.Other.Proofs.HigherCategory.SegalSpace.Delooping

/-!
# Faces in finite pointed sets

The pointed maps of faces of ordinals can be cancelled on the left, and a pointed map through two
different ones is one through their common face.

## Main results

* `Canon.SegalGamma.exists_common_face`
-/

open CategoryTheory Simplicial Opposite

namespace Canon

namespace SegalGamma

/-- The pointed map of a map of ordinals. -/
abbrev face {a b : SimplexCategory} (θ : a ⟶ b) : mk b.len ⟶ mk a.len :=
  ofSimplex.map θ.op

theorem face_id (a : SimplexCategory) : face (𝟙 a) = 𝟙 (mk a.len) :=
  ofSimplex.map_id (op a)

theorem face_comp {a b c : SimplexCategory} (θ : a ⟶ b) (η : b ⟶ c) :
    face (θ ≫ η) = face η ≫ face θ :=
  ofSimplex.map_comp η.op θ.op

/-- A map out of `⟨b⟩` through the pointed map of a split monomorphism of ordinals does so in
one way. -/
theorem face_cancel {a b : SimplexCategory} {d : a ⟶ b} {s : b ⟶ a} (hs : d ≫ s = 𝟙 a)
    {t : SegalGamma} {g g' : mk a.len ⟶ t} (h : face d ≫ g = face d ≫ g') : g = g' := by
  have := congrArg (face s ≫ ·) h
  simpa only [← Category.assoc, ← face_comp, hs, face_id, Category.id_comp] using this

/-- A map through two different faces is one through their common face. -/
theorem exists_common_face {m : ℕ} {t : SegalGamma} {p p' : Fin (m + 3)} (hp : p ≠ p')
    (g g' : mk (m + 1) ⟶ t)
    (h : face (SimplexCategory.δ p) ≫ g = face (SimplexCategory.δ p') ≫ g') :
    ∃ (d d' : (⦋m⦌ : SimplexCategory) ⟶ ⦋m + 1⦌) (k : mk m ⟶ t),
      d ≫ SimplexCategory.δ p = d' ≫ SimplexCategory.δ p' ∧
        g = face d ≫ k ∧ g' = face d' ≫ k := by
  wlog hlt : p < p' generalizing p p' g g'
  · obtain ⟨d, d', k, h₁, h₂, h₃⟩ := this hp.symm g' g h.symm
      (lt_of_le_of_ne (not_lt.1 hlt) hp.symm)
    exact ⟨d', d, k, h₁.symm, h₃, h₂⟩
  let f := face (SimplexCategory.δ p) ≫ g
  -- the endomorphisms through a face which `f` factors through fix `f`
  have fix : ∀ {x : Fin (m + 3)} {g₀ : mk (m + 1) ⟶ t}, face (SimplexCategory.δ x) ≫ g₀ = f →
      ∀ s : (⦋m + 2⦌ : SimplexCategory) ⟶ ⦋m + 1⦌, SimplexCategory.δ x ≫ s = 𝟙 _ →
        face (s ≫ SimplexCategory.δ x) ≫ f = f := by
    intro x g₀ hx s hs
    rw [face_comp, ← hx, Category.assoc]
    exact congrArg (face (SimplexCategory.δ x) ≫ ·) (by
      rw [← Category.assoc, ← face_comp, hs, face_id, Category.id_comp])
  obtain ⟨e, he, hep, hep'⟩ : ∃ e : (⦋m + 2⦌ : SimplexCategory) ⟶ ⦋m + 2⦌,
      face e ≫ f = f ∧ (∀ z, e.toOrderHom z ≠ p) ∧ ∀ z, e.toOrderHom z ≠ p' := by
    have key : ∀ {x y : Fin (m + 3)} {gx gy : mk (m + 1) ⟶ t},
        face (SimplexCategory.δ x) ≫ gx = f → face (SimplexCategory.δ y) ≫ gy = f →
        ∀ s : (⦋m + 2⦌ : SimplexCategory) ⟶ ⦋m + 1⦌, SimplexCategory.δ y ≫ s = 𝟙 _ →
          (SimplexCategory.δ y).toOrderHom (s.toOrderHom y) ≠ x →
        ∃ e : (⦋m + 2⦌ : SimplexCategory) ⟶ ⦋m + 2⦌, face e ≫ f = f ∧
          (∀ z, e.toOrderHom z ≠ x) ∧ ∀ z, e.toOrderHom z ≠ y := by
      intro x y gx gy hx hy s hs hsy
      obtain ⟨r, hr⟩ : ∃ r : (⦋m + 2⦌ : SimplexCategory) ⟶ ⦋m + 1⦌,
          SimplexCategory.δ x ≫ r = 𝟙 _ := by
        cases x using Fin.lastCases with
        | last => exact ⟨_, SimplexCategory.δ_comp_σ_succ' (Fin.succ_last _).symm⟩
        | cast x => exact ⟨_, SimplexCategory.δ_comp_σ_self⟩
      refine ⟨(r ≫ SimplexCategory.δ x) ≫ s ≫ SimplexCategory.δ y, ?_, fun z e ↦ ?_,
        fun z e ↦ Fin.succAbove_ne y _ e⟩
      · rw [face_comp, Category.assoc, fix hx r hr, fix hy s hs]
      · let w := (SimplexCategory.δ x).toOrderHom (r.toOrderHom z)
        rcases eq_or_ne w y with hw | hw
        · exact hsy ((congrArg (fun q ↦ (SimplexCategory.δ y).toOrderHom (s.toOrderHom q))
            hw).symm.trans e)
        · obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq hw
          refine Fin.succAbove_ne x (r.toOrderHom z) (?_ : w = x)
          have hsc : s.toOrderHom ((SimplexCategory.δ y).toOrderHom c) = c :=
            congrArg (fun θ : (⦋m + 1⦌ : SimplexCategory) ⟶ ⦋m + 1⦌ ↦ θ.toOrderHom c) hs
          exact hc.symm.trans ((congrArg (SimplexCategory.δ y).toOrderHom hsc).symm.trans
            ((congrArg (fun q ↦ (SimplexCategory.δ y).toOrderHom (s.toOrderHom q)) hc).trans e))
    cases p' using Fin.lastCases with
    | cast q =>
      refine key rfl h.symm (SimplexCategory.σ q) SimplexCategory.δ_comp_σ_self ?_
      simp [SimplexCategory.σ, SimplexCategory.δ, Fin.predAbove, Fin.succAbove,
        Fin.ext_iff, Fin.lt_def] at *
      omega
    | last =>
      cases p using Fin.cases with
      | zero =>
        refine key rfl h.symm (SimplexCategory.σ (Fin.last (m + 1)))
          (SimplexCategory.δ_comp_σ_succ' (Fin.succ_last _).symm) ?_
        simp [SimplexCategory.σ, SimplexCategory.δ, Fin.predAbove, Fin.succAbove,
          Fin.ext_iff, Fin.lt_def]
      | succ q =>
        obtain ⟨e, he, h₁, h₂⟩ := key h.symm rfl (SimplexCategory.σ q)
          SimplexCategory.δ_comp_σ_succ (by
            simp [SimplexCategory.σ, SimplexCategory.δ, Fin.predAbove, Fin.succAbove,
              Fin.ext_iff, Fin.lt_def] at *
            omega)
        exact ⟨e, he, h₂, h₁⟩
  obtain ⟨i, rfl⟩ : ∃ i : Fin (m + 2), i.castSucc = p :=
    ⟨_, Fin.castSucc_castPred p (ne_of_lt (hlt.trans_le (Fin.le_last _)))⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin (m + 2), j.succ = p' :=
    ⟨_, Fin.succ_pred p' (ne_of_gt ((Fin.zero_le _).trans_lt hlt))⟩
  have hij : i ≤ j := Fin.castSucc_lt_succ_iff.1 hlt
  obtain ⟨e', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' e _ hep'
  obtain ⟨ρ, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' e' i fun z hz ↦ hep z (by
    change (SimplexCategory.δ j.succ).toOrderHom (e'.toOrderHom z) = i.castSucc
    rw [hz]
    exact Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 hij))
  refine ⟨SimplexCategory.δ j, SimplexCategory.δ i, face ρ ≫ f,
    (SimplexCategory.δ_comp_δ hij).symm, ?_, ?_⟩
  · refine face_cancel (SimplexCategory.δ_comp_σ_self (i := i)) ?_
    rw [← Category.assoc, ← face_comp, ← SimplexCategory.δ_comp_δ hij, ← Category.assoc,
      ← face_comp]
    rw [Category.assoc] at he
    exact he.symm
  · refine face_cancel (SimplexCategory.δ_comp_σ_succ (i := j)) ?_
    rw [← Category.assoc, ← face_comp, ← Category.assoc, ← face_comp, ← h]
    rw [Category.assoc] at he
    exact he.symm

end SegalGamma

end Canon
