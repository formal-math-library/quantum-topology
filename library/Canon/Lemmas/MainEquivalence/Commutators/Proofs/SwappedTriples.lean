import Canon.Lemmas.MainEquivalence.Commutators.Proofs.CommutatorProducts

/-!
# A sheaf joined before a map of colours

A map `κ` of the images of two sheaves and a sheaf `V`, joined first, give another map of images.
With a further sheaf joined before it, this is the map for the exterior product of both sheaves.
Sheaves that commute with `κ` commute with it, too.

## Main results

* `SatakeTheory.MainEquivalence.SheafPair.conj_eq_conj`: two sheaves joined before a map.
* `SatakeTheory.MainEquivalence.IsCommutator.zero_of_isMap`: **commuting sheaves**.
-/

universe w u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement InfinityCat InfinityCat.Operators
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor FactorisationOperad
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {r s t l₁ l₃ n : ℕ}

section

variable {φ₁ : Fin (r + 1) → Fin (l₁ + 1)} {ψ₁ : Fin (s + 1) → Fin (l₁ + 1)}
  (h₁ : AreJointlySurjective φ₁ ψ₁) {φ₃ : Fin (s + 1) → Fin (l₃ + 1)}
  {ψ₃ : Fin (t + 1) → Fin (l₃ + 1)} (h₃ : AreJointlySurjective φ₃ ψ₃)
  {χ₁ : Fin (l₁ + 1) → Fin (n + 1)} {χ₃ : Fin (l₃ + 1) → Fin (n + 1)}
  {ω₁ : Fin (r + 1) → Fin (n + 1)} {ω₃ : Fin (t + 1) → Fin (n + 1)}
  (k₁ : AreJointlySurjective χ₁ ω₃) (k₃ : AreJointlySurjective ω₁ χ₃)

/-- **Three colours in the opposite order**: the last two, or the first two, may be joined first. -/
theorem joinFirst_swap_joinPair_swap (e₁ : ∀ i, χ₁ (φ₁ i) = ω₁ i)
    (e₂ : ∀ i, χ₁ (ψ₁ i) = χ₃ (φ₃ i)) (e₃ : ∀ i, ω₃ i = χ₃ (ψ₃ i)) :
    joinFirst.{w} h₁ (Equiv.swap 0 1) ≫ joinPair k₁ (Equiv.swap 0 1) =
      joinLast h₃ (Equiv.swap 0 1) ≫ joinPair k₃ (Equiv.swap 0 1) :=
  (isOrderedBy_ofOrder _ _ _ _ _ _ _ _).comp_eq_comp (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    (isOrderedBy_ofOrder _ _ _ _ _ _ _ _) (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    (q := fun a : Fin 3 => ![2, 1, 0] a) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)
    fun (a : Fin 3) (b : Fin 2) (b' : Fin 2) _ hb hb' _ _ i => match a, b, b', hb, hb' with
      | 0, 0, 0, _, _ => e₁ i
      | 1, 0, 1, _, _ => e₂ i
      | 2, 1, 1, _, _ => e₃ i

end

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O}
  {𝒳 : Type*} [Category* 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{u + 1}} {Φ : 𝒴 ⥤ 𝒳}
  {hΦ : KeepsOperations P Q Φ}

variable {l₂ : ℕ} {A A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))}
  {U : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))}
  {φ₁ : Fin (r + 1) → Fin (l₁ + 1)} {ψ₁ : Fin (s + 1) → Fin (l₁ + 1)}
  {h₁ : AreJointlySurjective φ₁ ψ₁} {φ₂ : Fin (r + 1) → Fin (l₂ + 1)}
  {ψ₂ : Fin (t + 1) → Fin (l₂ + 1)} {h₂ : AreJointlySurjective φ₂ ψ₂}
  {φ₃ : Fin (s + 1) → Fin (l₃ + 1)} {ψ₃ : Fin (t + 1) → Fin (l₃ + 1)}
  {χ₁ : Fin (l₁ + 1) → Fin (n + 1)}
  {χ₂ : Fin (l₂ + 1) → Fin (n + 1)} {χ₃ : Fin (l₃ + 1) → Fin (n + 1)}
  {ω₁ : Fin (r + 1) → Fin (n + 1)} {ω₂ : Fin (s + 1) → Fin (n + 1)}
  {ω₃ : Fin (t + 1) → Fin (n + 1)} {k₁ : AreJointlySurjective χ₁ ω₃}
  {k₂ : AreJointlySurjective ω₂ χ₂} {k₃ : AreJointlySurjective ω₁ χ₃}
  {κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'}

/-- **A sheaf joined before a join** is an exterior product joined before the map. -/
theorem SheafPair.conj_eq_conj (hP : HasTuples P) (hQ : HasTuples Q)
    (h₃ : AreJointlySurjective φ₃ ψ₃) (e₁ : ∀ i, χ₁ (φ₁ i) = ω₁ i)
    (e₁' : ∀ i, χ₁ (ψ₁ i) = ω₂ i) (e₃ : ∀ i, χ₃ (φ₃ i) = ω₂ i) (e₃' : ∀ i, χ₃ (ψ₃ i) = ω₃ i)
    {F : SheafPair R A V} {F' : SheafPair R A' V} {f}
    (hf : (F.image hΦ h₁ (Equiv.swap 0 1)).IsMap (F'.image hΦ h₁ (Equiv.swap 0 1)) κ f)
    {G : SheafPair R ((sheafRelabel ψ₁).obj V ⊗ (sheafRelabel φ₁).obj A) U}
    {G' : SheafPair R ((sheafRelabel ψ₁).obj V ⊗ (sheafRelabel φ₁).obj A') U} {g}
    (hg : (G.image hΦ k₁ (Equiv.swap 0 1)).IsMap (G'.image hΦ k₁ (Equiv.swap 0 1)) f g)
    {K : SheafPair R A ((sheafRelabel ψ₃).obj U ⊗ (sheafRelabel φ₃).obj V)}
    {K' : SheafPair R A' ((sheafRelabel ψ₃).obj U ⊗ (sheafRelabel φ₃).obj V)} {l}
    (hl : (K.image hΦ k₃ (Equiv.swap 0 1)).IsMap (K'.image hΦ k₃ (Equiv.swap 0 1)) κ l) :
    (colourImage R hΦ n).map (SheafTriple.firstIso e₁ e₁' _ V A).hom ≫ g ≫
        (colourImage R hΦ n).map (SheafTriple.firstIso e₁ e₁' _ V A').inv =
      (colourImage R hΦ n).map ((relabelTensor e₃ e₃' U V).hom ▷ (sheafRelabel ω₁).obj A) ≫ l ≫
        (colourImage R hΦ n).map ((relabelTensor e₃ e₃' U V).inv ▷ (sheafRelabel ω₁).obj A') := by
  obtain ⟨E⟩ := SheafTriple.nonempty R A V U hP
  obtain ⟨E'⟩ := SheafTriple.nonempty R A' V U hP
  obtain ⟨τ, hτ⟩ := SheafTriple.exists_isMap hQ E E' κ
  obtain ⟨m, hm₁⟩ := SheafTriple.exists_isJoinMap hτ
    (tripleFirst (ω₃ := ω₃) (Equiv.swap 0 1) h₁ e₁ e₁' ≫ pairedJoin k₁ (Equiv.swap 0 1))
    fun a => match a with | 0 => rfl | 1 => rfl | 2 => rfl
  replace hm₁ : SheafTriple.IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ
    (joinFirst h₁ (Equiv.swap 0 1) ≫ joinPair k₁ (Equiv.swap 0 1)) m := hm₁
  have hm₃ : SheafTriple.IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ
      (joinLast h₃ (Equiv.swap 0 1) ≫ joinPair k₃ (Equiv.swap 0 1)) m :=
    (joinFirst_swap_joinPair_swap h₁ h₃ k₁ k₃ e₁ (fun i => (e₁' i).trans (e₃ i).symm)
      fun i => (e₃' i).symm) ▸ hm₁
  let i := (colourImage R hΦ n).mapIso (SheafTriple.firstIso e₁ e₁' ((sheafRelabel ω₃).obj U) V A)
  let i' := (colourImage R hΦ n).mapIso (SheafTriple.firstIso e₁ e₁' ((sheafRelabel ω₃).obj U) V A')
  let j := (colourImage R hΦ n).mapIso
    (whiskerRightIso (relabelTensor e₃ e₃' U V) ((sheafRelabel ω₁).obj A))
  let j' := (colourImage R hΦ n).mapIso
    (whiskerRightIso (relabelTensor e₃ e₃' U V) ((sheafRelabel ω₁).obj A'))
  obtain ⟨D⟩ := SheafTriple.nonempty_firstJoin (h := h₁) hP E
  obtain ⟨D'⟩ := SheafTriple.nonempty_firstJoin (h := h₁) hP E'
  obtain ⟨L⟩ := SheafTriple.nonempty_lastJoin (h := h₃) hP E
  obtain ⟨L'⟩ := SheafTriple.nonempty_lastJoin (h := h₃) hP E'
  have hg' := D.isMap hQ hτ D' e₁ e₁' hm₁
    (hf.of_id (D.pair.isMap_image_id hP F _) (F'.isMap_image_id hP D'.pair _))
    (g := i.inv ≫ m ≫ i'.hom) (i.hom_inv_id_assoc _)
  have hl' := L.isMap hQ hτ hP L' e₃ e₃' hm₃ (g := j.inv ≫ m ≫ j'.hom) (j.hom_inv_id_assoc _)
  have eg := (MemberJoin.existsUnique_isMap hQ _ _ _).unique
    (hg.of_id (D.joined.isMap_image_id hP G _) (G'.isMap_image_id hP D'.joined _)) hg'
  have el := (MemberJoin.existsUnique_isMap hQ _ _ _).unique
    (hl.of_id (L.joined.isMap_image_id hP K _) (K'.isMap_image_id hP L'.joined _)) hl'
  rw [eg, el]
  change i.hom ≫ (i.inv ≫ m ≫ i'.hom) ≫ i'.inv = j.hom ≫ (j.inv ≫ m ≫ j'.hom) ≫ j'.inv
  simp

/-- **Maps that commute with a sheaf** still do so after another sheaf is joined before them. -/
theorem IsCommutator.zero_of_isMap (hP : HasTuples P) (hQ : HasTuples Q)
    [∀ n, Preadditive (Q.Fiber (wholeObj.{u} n))]
    [∀ n, Preadditive (ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))]
    [∀ n, (colourImage R hΦ n).Additive] (hU : IsCommutator hΦ U h₂ κ 0)
    (h₃ : AreJointlySurjective φ₃ ψ₃) (k₂ : AreJointlySurjective ω₂ χ₂)
    (k₃ : AreJointlySurjective ω₁ χ₃) (e₁ : ∀ i, χ₁ (φ₁ i) = ω₁ i)
    (e₁' : ∀ i, χ₁ (ψ₁ i) = ω₂ i) (e₂ : ∀ i, χ₂ (φ₂ i) = ω₁ i) (e₂' : ∀ i, χ₂ (ψ₂ i) = ω₃ i)
    (e₃ : ∀ i, χ₃ (φ₃ i) = ω₂ i) (e₃' : ∀ i, χ₃ (ψ₃ i) = ω₃ i)
    {F : SheafPair R A V} {F' : SheafPair R A' V} {f}
    (hf : (F.image hΦ h₁ (Equiv.swap 0 1)).IsMap (F'.image hΦ h₁ (Equiv.swap 0 1)) κ f) :
    IsCommutator hΦ U k₁ f 0 := by
  obtain ⟨E⟩ := SheafTriple.nonempty R A V U hP
  obtain ⟨E'⟩ := SheafTriple.nonempty R A' V U hP
  obtain ⟨τ, hτ⟩ := SheafTriple.exists_isMap hQ E E' κ
  obtain ⟨m₁, hm₁⟩ := SheafTriple.exists_isJoinMap hτ
    (tripleFirst (ω₃ := ω₃) (Equiv.swap 0 1) h₁ e₁ e₁' ≫ pairedJoin k₁ (Equiv.refl _))
    fun a => match a with | 0 => rfl | 1 => rfl | 2 => rfl
  replace hm₁ : SheafTriple.IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ
    (joinFirst h₁ (Equiv.swap 0 1) ≫ joinPair k₁ (Equiv.refl _)) m₁ := hm₁
  obtain ⟨m₂, hm₂⟩ := SheafTriple.exists_isJoinMap hτ
    (tripleOuter (ω₂ := ω₂) (Equiv.swap 0 1) h₂ e₂ e₂' ≫ pairedJoin k₂ (Equiv.refl _))
    fun a => match a with | 0 => rfl | 1 => rfl | 2 => rfl
  replace hm₂ : SheafTriple.IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ
    (joinOuter h₂ (Equiv.swap 0 1) ≫ joinPair k₂ (Equiv.refl _)) m₂ := hm₂
  obtain ⟨m₃, hm₃⟩ := SheafTriple.exists_isJoinMap hτ
    (tripleFirst (ω₃ := ω₃) (Equiv.swap 0 1) h₁ e₁ e₁' ≫ pairedJoin k₁ (Equiv.swap 0 1))
    fun a => match a with | 0 => rfl | 1 => rfl | 2 => rfl
  replace hm₃ : SheafTriple.IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ
    (joinFirst h₁ (Equiv.swap 0 1) ≫ joinPair k₁ (Equiv.swap 0 1)) m₃ := hm₃
  have h₁₂ : m₁ = m₂ := by
    obtain ⟨D⟩ := SheafTriple.nonempty_outerJoin (h := h₂) hP E
    obtain ⟨D'⟩ := SheafTriple.nonempty_outerJoin (h := h₂) hP E'
    obtain ⟨f₁, f₂, hf₁, hf₂, e⟩ := hU.exists_isMap hP D.pair D'.pair
    rw [Functor.map_zero, eq_comm, sub_eq_zero] at e
    subst e
    let i := (colourImage R hΦ n).mapIso
      (SheafTriple.outerIso e₂ e₂' U ((sheafRelabel ω₂).obj V) A)
    let i' := (colourImage R hΦ n).mapIso
      (SheafTriple.outerIso e₂ e₂' U ((sheafRelabel ω₂).obj V) A')
    have hm₁' : SheafTriple.IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ
        (joinOuter h₂ (Equiv.refl _) ≫ joinPair k₂ (Equiv.refl _)) m₁ :=
      (joinFirst_swap_joinPair h₁ h₂ k₁ k₂ (fun i => (e₁ i).trans (e₂ i).symm) e₁'
        fun i => (e₂' i).symm) ▸ hm₁
    have e := (MemberJoin.existsUnique_isMap hQ _ _ _).unique
      (D.isMap hQ hτ D' e₂ e₂' hm₁' hf₂ (g := i.inv ≫ m₁ ≫ i'.hom) (i.hom_inv_id_assoc _))
      (D.isMap hQ hτ D' e₂ e₂' hm₂ hf₁ (g := i.inv ≫ m₂ ≫ i'.hom) (i.hom_inv_id_assoc _))
    exact (cancel_mono i'.hom).1 ((cancel_epi i.inv).1 e)
  have h₂₃ : m₂ = m₃ := by
    obtain ⟨D⟩ := SheafTriple.nonempty_lastJoin (h := h₃) hP E
    obtain ⟨D'⟩ := SheafTriple.nonempty_lastJoin (h := h₃) hP E'
    let i := (colourImage R hΦ n).mapIso
      (whiskerRightIso (relabelTensor e₃ e₃' U V) ((sheafRelabel ω₁).obj A))
    let i' := (colourImage R hΦ n).mapIso
      (whiskerRightIso (relabelTensor e₃ e₃' U V) ((sheafRelabel ω₁).obj A'))
    have hm₂' : SheafTriple.IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ
        (joinLast h₃ (Equiv.refl _) ≫ joinPair k₃ (Equiv.swap 0 1)) m₂ :=
      (joinOuter_swap_joinPair h₂ h₃ k₂ k₃ e₂ (fun i => (e₃ i).symm)
        fun i => (e₂' i).trans (e₃' i).symm) ▸ hm₂
    have hm₃' : SheafTriple.IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ
        (joinLast h₃ (Equiv.swap 0 1) ≫ joinPair k₃ (Equiv.swap 0 1)) m₃ :=
      (joinFirst_swap_joinPair_swap h₁ h₃ k₁ k₃ e₁ (fun i => (e₁' i).trans (e₃ i).symm)
        fun i => (e₃' i).symm) ▸ hm₃
    have e := (MemberJoin.existsUnique_isMap hQ _ _ _).unique
      (D.isMap hQ hτ hP D' e₃ e₃' hm₂' (g := i.inv ≫ m₂ ≫ i'.hom) (i.hom_inv_id_assoc _))
      (D.isMap hQ hτ hP D' e₃ e₃' hm₃' (g := i.inv ≫ m₃ ≫ i'.hom) (i.hom_inv_id_assoc _))
    exact (cancel_mono i'.hom).1 ((cancel_epi i.inv).1 e)
  obtain ⟨D⟩ := SheafTriple.nonempty_firstJoin (h := h₁) hP E
  obtain ⟨D'⟩ := SheafTriple.nonempty_firstJoin (h := h₁) hP E'
  let i := (colourImage R hΦ n).mapIso (SheafTriple.firstIso e₁ e₁' ((sheafRelabel ω₃).obj U) V A)
  let i' := (colourImage R hΦ n).mapIso (SheafTriple.firstIso e₁ e₁' ((sheafRelabel ω₃).obj U) V A')
  replace hf := hf.of_id (D.pair.isMap_image_id hP F _) (F'.isMap_image_id hP D'.pair _)
  refine ⟨D.joined, D'.joined, i.inv ≫ m₃ ≫ i'.hom, i.inv ≫ m₁ ≫ i'.hom,
    D.isMap hQ hτ D' e₁ e₁' hm₃ hf (i.hom_inv_id_assoc _),
    D.isMap hQ hτ D' e₁ e₁' hm₁ hf (i.hom_inv_id_assoc _), ?_⟩
  rw [h₁₂, h₂₃, sub_self, Functor.map_zero]

end SatakeTheory.MainEquivalence
