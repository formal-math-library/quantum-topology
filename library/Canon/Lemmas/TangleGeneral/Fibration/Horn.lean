import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.TangleGeneral.Fibration.Cofree
import Canon.Lemmas.TangleGeneral.Fibration.Deformation
import Canon.Lemmas.TangleGeneral.Fibration.Paths

/-!
# Fibred families extend along horns

A family over a horn is fibrewise homotopy equivalent to the constant one at its vertex, by the
two homotopies of the horn through the map `x ↦ max x k`. So it is a deformation retract of a
product which extends over the simplex, and it extends as a family in the same cofree simplicial
set: the simplices added lie over simplices outside the horn, where no value is prescribed.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  Opposite Limits

open scoped SSet.modelCategoryQuillen

namespace TangleGeneral

variable {κ₀ : Type u} [Nonempty κ₀] {B : SSet.{u}}

/-- **A family over a subcomplex `A` which is joined by a span of trivial fibrations to the part
over `A` of a family over the whole base is itself the part over `A` of one.** -/
theorem exists_fibration_preimage_of_span (A : B.Subcomplex)
    (G : ((A : SSet.{u}) ⊗ cofree (ℕ → κ₀)).Subcomplex)
    (X : (B ⊗ cofree (ℕ → κ₀)).Subcomplex) [Fibration (X.ι ≫ fst B (cofree (ℕ → κ₀)))]
    {Z : SSet.{u}} (a : Z ⟶ (G : SSet.{u}))
    (b : Z ⟶ (X.preimage (A.ι ▷ cofree (ℕ → κ₀)) : SSet.{u}))
    (ha : (MorphismProperty.monomorphisms SSet.{u}).rlp a)
    (hb : (MorphismProperty.monomorphisms SSet.{u}).rlp b)
    (hab : a ≫ G.ι ≫ fst _ _ = b ≫ (X.preimage (A.ι ▷ cofree (ℕ → κ₀))).ι ≫ fst _ _) :
    ∃ F : (B ⊗ cofree (ℕ → κ₀)).Subcomplex, Fibration (F.ι ≫ fst B (cofree (ℕ → κ₀))) ∧
      F.preimage (A.ι ▷ cofree (ℕ → κ₀)) = G := by
  classical
  let V : SSet.{u} := cofree (ℕ → κ₀)
  let X₀ : ((A : SSet.{u}) ⊗ V).Subcomplex := X.preimage (A.ι ▷ V)
  have : Mono (lift (G.ι ≫ fst (A : SSet.{u}) V) (G.ι ≫ snd (A : SSet.{u}) V)) := by
    rw [lift_comp_fst_snd]
    infer_instance
  obtain ⟨k, r, H, hk, hkp, hku, hH₀, hH₁, hHq, hHk⟩ := exists_deformation_of_span
    (G.ι ≫ fst (A : SSet.{u}) V) (X₀.ι ≫ fst _ _) (G.ι ≫ snd (A : SSet.{u}) V)
    rlp_monomorphisms_from_cofree a b ha hb hab
  have hX₀ : SSet.Subcomplex.range (X₀.ι ≫ A.ι ▷ V) ≤ X := by
    rintro n _ ⟨z, rfl⟩
    exact z.2
  let f₀ : (X₀ : SSet.{u}) ⟶ (X : SSet.{u}) := SSet.Subcomplex.lift _ hX₀
  let t : (X₀ : SSet.{u}) ⊗ V ⟶ (X : SSet.{u}) ⊗ V := f₀ ▷ V
  let q : (X : SSet.{u}) ⊗ V ⟶ B := fst _ _ ≫ X.ι ≫ fst B V
  have : SSet.KanComplex V := kanComplex_cofree
  have := HigherCat.fibration_fst (X : SSet.{u}) V
  have : Fibration q := inferInstanceAs (Fibration (_ ≫ _))
  have ht_inj : ∀ n, Function.Injective (t.app n) := by
    rintro n ⟨⟨⟨a₁, w₁⟩, h₁⟩, v₁⟩ ⟨⟨⟨a₂, w₂⟩, h₂⟩, v₂⟩ h
    have ha : a₁.1 = a₂.1 := congrArg (fun z : ((X : SSet.{u}) ⊗ V).obj n => z.1.1.1) h
    have hw : w₁ = w₂ := congrArg (fun z : ((X : SSet.{u}) ⊗ V).obj n => z.1.1.2) h
    have hv : v₁ = v₂ := congrArg (fun z : ((X : SSet.{u}) ⊗ V).obj n => z.2) h
    obtain rfl := Subtype.ext ha
    subst hw hv
    rfl
  have : Mono t := by
    have : ∀ n, Mono (t.app n) := fun n => (mono_iff_injective _).2 (ht_inj n)
    exact NatTrans.mono_of_mono_app _
  have ht : SSet.Subcomplex.range t = A.preimage q := by
    refine le_antisymm ?_ ?_
    · rintro n _ ⟨⟨⟨⟨a, w⟩, h⟩, v⟩, rfl⟩
      exact a.2
    · rintro n ⟨⟨⟨s, w⟩, h⟩, v⟩ hs
      exact ⟨(⟨(⟨s, hs⟩, w), h⟩, v), rfl⟩
  have htq : t ≫ q = fst _ _ ≫ X₀.ι ≫ fst _ _ ≫ A.ι := rfl
  obtain ⟨S, hS, hSq⟩ := exists_subcomplex_fibration_of_deformation q A t ht k r (H ≫ t)
    (by rw [Category.assoc, htq, reassoc_of% hHq]) (by rw [reassoc_of% hH₀])
    (by rw [reassoc_of% hH₁]) (by rw [reassoc_of% hHk])
  choose e he using exists_injective_pair κ₀
  let c : ∀ m : SimplexCategory, ((X : SSet.{u}) ⊗ V).obj (op m) → (ℕ → κ₀) := fun m w =>
    if h : ∃ y, (k ≫ t).app (op m) y = w then
      (G.ι ≫ snd (A : SSet.{u}) V).app (op m) h.choose m (𝟙 m)
    else e m (w.1.1.2, w.2)
  let v : (X : SSet.{u}) ⊗ V ⟶ V := cofreeLift c
  have hkt : ∀ n, Function.Injective ((k ≫ t).app n) := fun n =>
    (ht_inj n).comp ((mono_iff_injective (k.app n)).1 inferInstance)
  have hv : (k ≫ t) ≫ v = G.ι ≫ snd (A : SSet.{u}) V := cofree_hom_ext fun m y => by
    refine (cofreeLift_app_id c m _).trans ?_
    have h : ∃ y', (k ≫ t).app (op m) y' = (k ≫ t).app (op m) y := ⟨y, rfl⟩
    refine (dif_pos h).trans ?_
    rw [hkt _ h.choose_spec]
  have hkq : ∀ n y, q.app n ((k ≫ t).app n y) = (y.1.1 : A.obj n).1 := by
    intro n y
    exact congrArg Subtype.val (app_congr hkp n y)
  let g : (S : SSet.{u}) ⟶ B ⊗ V := S.ι ≫ lift q v
  have hg : Mono g := by
    have hinj : ∀ n, Function.Injective (g.app n) := by
      rintro ⟨m⟩ ⟨w, hw⟩ ⟨w', hw'⟩ h
      have hq : q.app (op m) w = q.app (op m) w' := by
        have := congrArg ((fst B V).app (op m)) h
        exact this
      have hv' : v.app (op m) w = v.app (op m) w' := by
        have := congrArg ((snd B V).app (op m)) h
        exact this
      apply Subtype.ext
      by_cases hA : q.app (op m) w ∈ A.obj (op m)
      · obtain ⟨y, rfl⟩ : w ∈ (SSet.Subcomplex.range (k ≫ t)).obj _ := hS.le _ ⟨hw, hA⟩
        obtain ⟨y', rfl⟩ : w' ∈ (SSet.Subcomplex.range (k ≫ t)).obj _ :=
          hS.le _ ⟨hw', show q.app (op m) w' ∈ A.obj (op m) from hq ▸ hA⟩
        refine congrArg ((k ≫ t).app (op m))
          (show y = y' from Subtype.ext (Prod.ext (Subtype.ext ?_) ?_))
        · rw [← hkq, ← hkq]
          exact hq
        · exact ((app_congr hv (op m) y).symm.trans hv').trans (app_congr hv (op m) y')
      · have hout : ∀ z : ((X : SSet.{u}) ⊗ V).obj (op m), q.app (op m) z ∉ A.obj (op m) →
            v.app (op m) z m (𝟙 m) = e m (z.1.1.2, z.2) := fun z hz => by
          refine (cofreeLift_app_id c m z).trans (dif_neg ?_)
          rintro ⟨y, rfl⟩
          exact hz (hkq _ y ▸ y.1.1.2)
        have h' := congrFun (congrFun hv' m) (𝟙 m)
        rw [hout w hA, hout w' (hq ▸ hA)] at h'
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj (he m h')
        exact Prod.ext (Subtype.ext (Prod.ext hq h₁)) h₂
    have : ∀ n, Mono (g.app n) := fun n => (mono_iff_injective _).2 (hinj n)
    exact NatTrans.mono_of_mono_app _
  refine ⟨SSet.Subcomplex.range g, ?_, le_antisymm ?_ ?_⟩
  · have : (SSet.Subcomplex.range g).ι ≫ fst B V =
        inv (SSet.Subcomplex.toRange g) ≫ S.ι ≫ q := by
      rw [IsIso.eq_inv_comp, SSet.Subcomplex.toRange_ι_assoc]
      simp [g]
    rw [this]
    infer_instance
  · rintro n ⟨s, w⟩ ⟨⟨z, hz⟩, h⟩
    have hq : q.app n z = s.1 := congrArg (fun x : (B ⊗ V).obj n => x.1) h
    obtain ⟨y, rfl⟩ : z ∈ (SSet.Subcomplex.range (k ≫ t)).obj _ :=
      hS.le _ ⟨hz, show q.app n z ∈ A.obj n from hq.symm ▸ s.2⟩
    have hw : v.app n ((k ≫ t).app n y) = w := congrArg (fun x : (B ⊗ V).obj n => x.2) h
    have hy : y.1 = (s, w) := Prod.ext (Subtype.ext ((hkq n y).symm.trans hq))
      ((app_congr hv n y).symm.trans hw)
    exact hy ▸ y.2
  · intro n z hz
    have hmem : (k ≫ t).app n ⟨z, hz⟩ ∈ S.obj n := (hS.ge n ⟨⟨z, hz⟩, rfl⟩).1
    exact ⟨⟨_, hmem⟩, Prod.ext (hkq n ⟨z, hz⟩) (app_congr hv n ⟨z, hz⟩)⟩

/-- A monotone map of vertices which moves each vertex only to itself or to `i` gives a homotopy
of the horn `Λ[n + 1, i]`. -/
theorem exists_hornHomotopy {n : ℕ} (i : Fin (n + 2)) (f : Fin (n + 2) × Fin 2 →o Fin (n + 2))
    (hf : ∀ p, f p = p.1 ∨ f p = i) :
    ∃ H : (Λ[n + 1, i] : SSet.{u}) ⊗ Δ[1] ⟶ Λ[n + 1, i],
      H ≫ Λ[n + 1, i].ι = Λ[n + 1, i].ι ▷ Δ[1] ≫ InfinityCat.mapOfPair f := by
  have h : SSet.Subcomplex.range (Λ[n + 1, i].ι ▷ Δ[1] ≫ InfinityCat.mapOfPair f) ≤
      Λ[n + 1, i] := by
    rintro ⟨m⟩ _ ⟨⟨⟨s, hs⟩, t⟩, rfl⟩
    rw [SSet.mem_horn_iff] at hs ⊢
    intro h
    refine hs (Set.eq_univ_of_forall fun j => ?_)
    rcases h.ge (Set.mem_univ j) with ⟨l, hl⟩ | hj
    · rcases hf (SSet.stdSimplex.asOrderHom s l, SSet.stdSimplex.asOrderHom t l) with h' | h'
      · exact Or.inl ⟨l, h'.symm.trans hl⟩
      · exact Or.inr (hl.symm.trans h')
    · exact Or.inr hj
  exact ⟨SSet.Subcomplex.lift _ h, SSet.Subcomplex.lift_ι _ _⟩

/-- **A fibred family over a horn extends to the simplex.** -/
theorem exists_fibration_preimage_horn {n : ℕ} (i : Fin (n + 2))
    (G : ((Λ[n + 1, i] : SSet.{u}) ⊗ cofree (ℕ → κ₀)).Subcomplex)
    [Fibration (G.ι ≫ fst _ _)] :
    ∃ F : ((Δ[n + 1] : SSet.{u}) ⊗ cofree (ℕ → κ₀)).Subcomplex,
      Fibration (F.ι ≫ fst _ _) ∧ F.preimage (Λ[n + 1, i].ι ▷ cofree (ℕ → κ₀)) = G := by
  have hi : (SSet.stdSimplex.obj₀Equiv.symm i : (Δ[n + 1] : SSet.{u}) _⦋0⦌) ∈
      Λ[n + 1, i].obj (op ⦋0⦌) := by
    rw [SSet.mem_horn_iff]
    intro h
    obtain ⟨j, hj⟩ := exists_ne i
    rcases h.ge (Set.mem_univ j) with ⟨l, hl⟩ | hj'
    · exact hj hl.symm
    · exact hj hj'
  let c₀ : (Δ[n + 1] : SSet.{u}) ⟶ Λ[n + 1, i] := SSet.const ⟨_, hi⟩
  obtain ⟨H, hH⟩ := exists_hornHomotopy.{u} i
    ⟨fun p => if p.2 = 0 then p.1 else max p.1 i, fun p q hpq => by
      have h2 : p.2 ≤ q.2 := hpq.2
      dsimp only
      split_ifs with hp hq
      · exact hpq.1
      · exact le_max_of_le_left hpq.1
      · exact absurd (le_antisymm (h2.trans_eq ‹q.2 = 0›) (Fin.zero_le _)) hp
      · exact max_le_max hpq.1 le_rfl⟩ fun p => by
      by_cases hp : p.2 = 0
      · exact Or.inl (if_pos hp)
      · exact (max_choice p.1 i).imp ((if_neg hp).trans ·) ((if_neg hp).trans ·)
  obtain ⟨H', hH'⟩ := exists_hornHomotopy.{u} i
    ⟨fun p => if p.2 = 0 then i else max p.1 i, fun p q hpq => by
      have h2 : p.2 ≤ q.2 := hpq.2
      dsimp only
      split_ifs with hp hq
      · exact le_rfl
      · exact le_max_right _ _
      · exact absurd (le_antisymm (h2.trans_eq ‹q.2 = 0›) (Fin.zero_le _)) hp
      · exact max_le_max hpq.1 le_rfl⟩ fun p => by
      by_cases hp : p.2 = 0
      · exact Or.inr (if_pos hp)
      · exact (max_choice p.1 i).imp ((if_neg hp).trans ·) ((if_neg hp).trans ·)
  have h0 : SSet.ι₀ ≫ H = 𝟙 _ := by
    rw [← cancel_mono Λ[n + 1, i].ι, Category.assoc, hH]
    ext ⟨m⟩ ⟨s, hs⟩
    apply SSet.stdSimplex.ext
    intro l
    exact if_pos (rfl : (0 : Fin 2) = 0) (e := max (SSet.stdSimplex.asOrderHom s l) i)
  have h0' : SSet.ι₀ ≫ H' = Λ[n + 1, i].ι ≫ c₀ := by
    rw [← cancel_mono Λ[n + 1, i].ι, Category.assoc, hH']
    ext ⟨m⟩ ⟨s, hs⟩
    apply SSet.stdSimplex.ext
    intro l
    exact if_pos (rfl : (0 : Fin 2) = 0) (e := max (SSet.stdSimplex.asOrderHom s l) i)
  have h1 : SSet.ι₁ ≫ H' = SSet.ι₁ ≫ H := by
    rw [← cancel_mono Λ[n + 1, i].ι, Category.assoc, hH', Category.assoc, hH]
    ext ⟨m⟩ ⟨s, hs⟩
    apply SSet.stdSimplex.ext
    intro l
    exact (if_neg (by decide : ¬(1 : Fin 2) = 0) (t := i)).trans
      (if_neg (by decide : ¬(1 : Fin 2) = 0) (t := SSet.stdSimplex.asOrderHom s l)).symm
  obtain ⟨Z, a, b, ha, hb, hab⟩ := exists_span_of_homotopy H G h0 rfl
  obtain ⟨Z', a', b', ha', hb', hab'⟩ := exists_span_of_homotopy H' G h0' h1
  obtain ⟨W, c, d, hc, hd, hcd⟩ := exists_span_comp a b a' b' ha hb ha' hb' hab hab'
  have := fibration_preimage G c₀
  obtain ⟨F, hF, hF'⟩ := exists_fibration_preimage_of_span Λ[n + 1, i]
    (G.preimage (𝟙 (Λ[n + 1, i] : SSet.{u}) ▷ _)) (G.preimage (c₀ ▷ _))
    c (d ≫ (SSet.Subcomplex.eqToIso (preimage_comp_whiskerRight G c₀ Λ[n + 1, i].ι)).hom)
    hc (MorphismProperty.comp_mem _ _ _ hd (MorphismProperty.rlp_of_isIso _ _))
    (by rw [Category.assoc]; exact hcd)
  exact ⟨F, hF, hF'.trans (preimage_id_whiskerRight G)⟩

end TangleGeneral
