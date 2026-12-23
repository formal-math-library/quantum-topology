/-
The maps of two bands commute.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandPair
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandWords

/-!
# The maps of two bands commute

## Main results

* `TuraevViro.Excision.IsBandGluing.exists_kept`, `TuraevViro.Excision.IsBandGluing.tube_kept`:
  the vertices and the tube vertex of discs left by a band.
* `TuraevViro.Excision.IsBandPair.summand_symm`: a summand of one order is one of the other.
* `TuraevViro.Excision.IsBandPair.bandMap_comp_bandMap`: **two bands attached in either order
  have the same map.**
-/

universe w v u

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex StringNet
open ShortProofs.TuraevViroExtended
open scoped TensorProduct

/-- Two morphisms with one cast differ by a cast. -/
theorem comp_eqToHom_eq_of_left {C : Type u} [Category.{v} C] {X A B B' : C} {x : X ⟶ A}
    {y : X ⟶ B} {z : X ⟶ B'} {q : B = B'} (hx : ∀ r : A = B', x ≫ eqToHom r = z)
    (hy : y ≫ eqToHom q = z) (p : A = B) : x ≫ eqToHom p = y :=
  comp_eqToHom_of_comp_eqToHom ((hx (p.trans q)).trans hy.symm) p

/-- Two double sums taken in either order. -/
theorem sum_smul_sum_comm {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {X Y : Type*} [Fintype X] [Fintype Y] {m : X → ℕ} {n : Y → ℕ} (c : ∀ x, Fin (m x) → R)
    (d : ∀ y, Fin (n y) → R) (F : ∀ x, Fin (m x) → ∀ y, Fin (n y) → M) :
    ∑ x, ∑ i, c x i • ∑ y, ∑ j, d y j • F x i y j =
      ∑ y, ∑ j, d y j • ∑ x, ∑ i, c x i • F x i y j := by
  simp only [Finset.smul_sum]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _

variable {n₀ n₁ n₂ n : ℕ} {ι₀ ι₁ ι₂ ι α β J I : Type}
  {K₀ : PreAbstractSimplicialComplex (Fin n₀)} {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {U : DiscClosure K₀ P₀ v₀} {T₁ : DiscClosure K₁ P₁ v₁} {T₂ : DiscClosure K₂ P₂ v₂}
  {T : DiscClosure K P v} {a b c d : ι₀} {c' d' : ι₁} {a' b' : ι₂} {jA : ι₁ → ι₀}
  {jB : ι₂ → ι₀} {jA' : ι → ι₂} {jB' : ι → ι₁} {embA : α → K₁.Dart} {embB : β → K₂.Dart}
  {embA' : α → K.Dart} {embB' : β → K.Dart} {ιA : K₀.Dart ⊕ Bool → K₁.Dart}
  {ιB : K₀.Dart ⊕ Bool → K₂.Dart} {ιA' : K₂.Dart ⊕ Bool → K.Dart}
  {ιB' : K₁.Dart ⊕ Bool → K.Dart} {wordA : J → List α} {LA : List α}
  {PA : MergePlan wordA LA} {wordB : I → List β} {LB : List β} {PB : MergePlan wordB LB}
  {cellA : J → K₁.OrdTriangle} {cellB : I → K₂.OrdTriangle} {cellA' : J → K.OrdTriangle}
  {cellB' : I → K.OrdTriangle}
  {keepA : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} → K₁.OrdTriangle ⊕ ι₁}
  {keepB : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr d} → K₂.OrdTriangle ⊕ ι₂}
  {keepA' : {f : K₂.OrdTriangle ⊕ ι₂ // f ≠ Sum.inr b'} → K.OrdTriangle ⊕ ι}
  {keepB' : {f : K₁.OrdTriangle ⊕ ι₁ // f ≠ Sum.inr d'} → K.OrdTriangle ⊕ ι}
  {emA : K₀.OrdEdge ⊕ PUnit.{1} → K₁.OrdEdge} {emB : K₀.OrdEdge ⊕ PUnit.{1} → K₂.OrdEdge}
  {emA' : K₂.OrdEdge ⊕ PUnit.{1} → K.OrdEdge} {emB' : K₁.OrdEdge ⊕ PUnit.{1} → K.OrdEdge}
  (h : IsBandPair a b c d c' d' a' b' jA jB jA' jB' embA embB embA' embB' ιA ιB ιA' ιB')
  (hA : IsBandGluing PA U T₁ a b jA embA cellA ιA keepA emA)
  (hB : IsBandGluing PB U T₂ c d jB embB cellB ιB keepB emB)
  (hA' : IsBandGluing PA T₂ T a' b' jA' embA' cellA' ιA' keepA' emA')
  (hB' : IsBandGluing PB T₁ T c' d' jB' embB' cellB' ιB' keepB' emB')
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Summands

variable {l : K₀.OrdEdge → SimpleClass C} {Y₀ : ι₀ → Center C}
  {ψ : ∀ f, 𝟙_ C ⟶ cellWord U.toMap U.orientation U.base (U.colours Y₀) l f}
  {labA : K₁.OrdEdge → SimpleClass C}
  {ZA : ∀ f, 𝟙_ C ⟶ cellWord T₁.toMap T₁.orientation T₁.base (T₁.colours (Y₀ ∘ jA)) labA f}
  (hlA₀ : ∀ z, labA (T₁.toMap.edge (ιA (Sum.inl z))) = l (U.toMap.edge z))
  (hkA : ∀ (f : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b}) (_ : f.1 ≠ Sum.inr a) p,
    ZA (keepA f) ≫ eqToHom p = ψ f.1)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] [Linear k C] in
include hA hlA₀ hkA in
/-- A disc left by a band keeps its vertex. -/
theorem IsBandGluing.exists_kept (e : ι₁) :
    ∃ p, ZA (Sum.inr e) = ψ (Sum.inr (jA e)) ≫ eqToHom p := by
  have hf := hA.keep_disc e
  refine exists_eqToHom_of_comp_eqToHom (comp_eqToHom_congr ZA hf
    (hkA _ fun he => (hA.disc_ne e).1 (Sum.inr_injective he)) ?_)
  rw [← hf]
  exact hA.word_keep Y₀ (fun e => (l e).out) (fun e => (labA e).out)
    (fun z => congrArg (fun S : SimpleClass C => S.out) (hlA₀ z)) _
    fun he => (hA.disc_ne e).1 (Sum.inr_injective he)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] in
include hA hlA₀ hkA in
/-- The tube vertex between two discs left by a band. -/
theorem IsBandGluing.tube_kept (e e' : ι₁)
    (hne : (Sum.inr (jA e) : K₀.OrdTriangle ⊕ ι₀) ≠ Sum.inr (jA e'))
    (hne' : (Sum.inr e : K₁.OrdTriangle ⊕ ι₁) ≠ Sum.inr e')
    (π : Y₀ (jA e') ⊗ Y₀ (jA e) ⟶ 𝟙_ (Center C)) (κ : SimpleClass C) (c₀ : k) {W : C} (q) (p) :
    (c₀ • tubeVertex T₁.orientation hne' (T₁.colours (Y₀ ∘ jA))
        (fun e => (Sum.elim labA (fun _ => κ) e).out) rfl rfl π
        (ZA (Sum.inr e)) (ZA (Sum.inr e'))) ≫ eqToHom (Y := W) p =
      (c₀ • tubeVertex U.orientation hne (U.colours Y₀)
        (fun e => (Sum.elim l (fun _ => κ) e).out) rfl rfl π
        (ψ (Sum.inr (jA e))) (ψ (Sum.inr (jA e')))) ≫ eqToHom q := by
  have hout := fun z => congrArg (fun S : SimpleClass C => S.out) (hlA₀ z)
  obtain ⟨u, hu⟩ := tubeVertex_congr U.orientation hne T₁.orientation hne'
    (U.colours Y₀) (T₁.colours (Y₀ ∘ jA)) (fun e => (Sum.elim l (fun _ => κ) e).out)
    (fun e => (Sum.elim labA (fun _ => κ) e).out)
    (hA.map_leg (fun e => (l e).out) (fun e => (labA e).out) hout e)
    (hA.map_leg (fun e => (l e).out) (fun e => (labA e).out) hout e') rfl rfl rfl rfl rfl π
    (ψ (Sum.inr (jA e))) (ψ (Sum.inr (jA e'))) (ZA (Sum.inr e)) (ZA (Sum.inr e'))
    (hA.exists_kept hlA₀ hkA e) (hA.exists_kept hlA₀ hkA e')
  rw [hu]
  simp

variable {κ : SimpleClass C} {μ : α → SimpleClass C} {χA : ∀ x, 𝟙_ C ⟶ listObj
    (fun y => signed (T₁.orientation.1 (embA y)) (μ y).out) (wordA x)}
  {ν : β → SimpleClass C} {χB : ∀ x, 𝟙_ C ⟶ listObj
    (fun y => signed (T₂.orientation.1 (embB y)) (ν y).out) (wordB x)}
  (hlA : ∀ x, labA (T₁.toMap.edge (embA x)) = μ x)
  (hbA : ∀ x p, ZA (Sum.inl (cellA x)) ≫ eqToHom p = χA x)
  {labB : K₂.OrdEdge → SimpleClass C}
  {ZB : ∀ f, 𝟙_ C ⟶ cellWord T₂.toMap T₂.orientation T₂.base (T₂.colours (Y₀ ∘ jB)) labB f}
  (hlB₀ : ∀ z, labB (T₂.toMap.edge (ιB (Sum.inl z))) = l (U.toMap.edge z))
  (hlB : ∀ x, labB (T₂.toMap.edge (embB x)) = ν x)
  (hbB : ∀ x p, ZB (Sum.inl (cellB x)) ≫ eqToHom p = χB x)
  (hkB : ∀ (f : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr d}) (_ : f.1 ≠ Sum.inr c) p,
    ZB (keepB f) ≫ eqToHom p = ψ f.1)
  {κ' : SimpleClass C} {lab : K.OrdEdge → SimpleClass C}
  {Z : ∀ f, 𝟙_ C ⟶ cellWord T.toMap T.orientation T.base (T.colours ((Y₀ ∘ jA) ∘ jB')) lab f}
  (hem : ∀ s, lab (emB' s) = Sum.elim labA (fun _ => κ') s)
  (hl : ∀ x, lab (T.toMap.edge (embB' x)) = ν x)
  (hb : ∀ x p, Z (Sum.inl (cellB' x)) ≫ eqToHom p = χB x)
  (hk : ∀ (f : {f : K₁.OrdTriangle ⊕ ι₁ // f ≠ Sum.inr d'}) (_ : f.1 ≠ Sum.inr c') p,
    Z (keepB' f) ≫ eqToHom p = ZA f.1)
  (hκ : ∀ x ∈ LA, ιA' (Sum.inr false) = embA' x → μ x = κ)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] [Linear k C] in
include h hA hB hA' hB' hlA₀ hkA hlA hbA hlB₀ hlB hbB hkB hem hl hb hk hκ in
/-- A summand of one order is one of the other. -/
theorem IsBandPair.summand_symm :
    (∀ s, lab (emA' s) = Sum.elim labB (fun _ => κ) s) ∧
      (∀ x, lab (T.toMap.edge (embA' x)) = μ x) ∧
      (∀ x p, (Z (Sum.inl (cellA' x)) ≫ eqToHom
        (congrArg (fun Y => cellWord T.toMap T.orientation T.base (T.colours Y) lab _)
          (congrArg (Y₀ ∘ ·) h.discs))) ≫ eqToHom p = χA x) ∧
      ∀ (f : {f : K₂.OrdTriangle ⊕ ι₂ // f ≠ Sum.inr b'}) (_ : f.1 ≠ Sum.inr a') p,
        (Z (keepA' f) ≫ eqToHom
          (congrArg (fun Y => cellWord T.toMap T.orientation T.base (T.colours Y) lab _)
            (congrArg (Y₀ ∘ ·) h.discs))) ≫ eqToHom p = ZB f.1 := by
  obtain rfl := h.left_first
  obtain rfl := h.right_first
  obtain rfl := h.left_second
  obtain rfl := h.right_second
  have hband : ∀ x, lab (T.toMap.edge (embA' x)) = μ x := fun x => by
    rw [← h.band_first, ← hB'.isMerged.edge_apply (Sum.inl (embA x))]
    exact (hem (Sum.inl _)).trans (hlA x)
  refine ⟨fun s => ?_, hband, fun x p => ?_, fun f hf p => ?_⟩
  · rcases s with e | e
    · rcases hB.edge_cases e with ⟨x, rfl⟩ | ⟨z, -, rfl⟩
      · refine (congrArg lab (hA'.isMerged.edge_apply (Sum.inl (embB x)))).trans ?_
        rw [h.band_second]
        exact (hl x).trans (hlB x).symm
      · refine (congrArg lab (hA'.isMerged.edge_apply (Sum.inl (ιB (Sum.inl z))))).trans ?_
        rw [← h.old, ← hB'.isMerged.edge_apply (Sum.inl (ιA (Sum.inl z)))]
        exact (hem (Sum.inl _)).trans ((hlA₀ z).trans (hlB₀ z).symm)
    · obtain ⟨x, hx, he⟩ := hA'.exists_inr false
      refine Eq.trans ?_ (hκ x hx he)
      rw [← hband x, ← he]
      exact congrArg lab (hA'.isMerged.edge_apply (Sum.inr false))
  · rw [Category.assoc, eqToHom_trans]
    refine comp_eqToHom_congr Z (h.keep_cell hA hA' hB' x) (fun p => ?_) _
    have q : cellWord T₁.toMap T₁.orientation T₁.base (T₁.colours (Y₀ ∘ jA)) labA
        (Sum.inl (cellA x)) = _ := hA.word_band (Y₀ ∘ jA) (fun e => (labA e).out) _
      (fun _ => rfl) (fun y => (μ y).out)
      (fun y => congrArg (fun S : SimpleClass C => S.out) (hlA y)) x
    refine Eq.trans ?_ (hbA x q)
    rw [← hk ⟨_, Sum.inl_ne_inr⟩ Sum.inl_ne_inr (p.trans q.symm)]
    simp
  · simp only [Category.assoc, eqToHom_trans]
    rcases hB.cell_or_keep f.1 with ⟨x, hx⟩ | ⟨g, hgc, hg⟩
    · obtain ⟨f, hfb⟩ := f
      obtain rfl : f = Sum.inl (cellB x) := hx
      have hf' := h.symm.keep_cell hB hB' hA' x
      have q₁ : cellWord T₂.toMap T₂.orientation T₂.base (T₂.colours (Y₀ ∘ jB)) labB
          (Sum.inl (cellB x)) = _ := hB.word_band (Y₀ ∘ jB) (fun e => (labB e).out) _
        (fun _ => rfl) (fun y => (ν y).out)
        (fun y => congrArg (fun S : SimpleClass C => S.out) (hlB y)) x
      exact comp_eqToHom_eq_of_left (comp_eqToHom_congr Z hf'.symm (hb x)) (hbB x q₁) _
    · obtain ⟨f, hfb⟩ := f
      obtain ⟨g, hgd⟩ := g
      subst hg
      have ha : g ≠ Sum.inr (jB a') := fun he => hf (by
        subst he
        exact hB.keep_disc a')
      have hb' : g ≠ Sum.inr (jB b') := fun he => hfb (by
        subst he
        exact hB.keep_disc b')
      obtain ⟨h₁, h₂, hne, -, he⟩ := h.keep_keep hA hB hA' hB' ha hb' hgc hgd
      have q₁ : cellWord T₂.toMap T₂.orientation T₂.base (T₂.colours (Y₀ ∘ jB)) labB
          (keepB ⟨g, hgd⟩) = _ := hB.word_keep Y₀ (fun e => (l e).out)
        (fun e => (labB e).out)
        (fun z => congrArg (fun S : SimpleClass C => S.out) (hlB₀ z)) ⟨g, hgd⟩ hgc
      have q₂ : cellWord T₁.toMap T₁.orientation T₁.base (T₁.colours (Y₀ ∘ jA)) labA
          (keepA ⟨g, hb'⟩) = _ := hA.word_keep Y₀ (fun e => (l e).out)
        (fun e => (labA e).out)
        (fun z => congrArg (fun S : SimpleClass C => S.out) (hlA₀ z)) ⟨g, hb'⟩ ha
      refine comp_eqToHom_eq_of_left (comp_eqToHom_congr Z he fun p' => ?_)
        (hkB ⟨g, hgd⟩ hgc q₁) _
      rw [← hkA ⟨g, hb'⟩ ha q₂, ← hk ⟨_, h₁⟩ hne (p'.trans q₂.symm)]
      simp

end Summands

include h hA hB hA' hB' in
/-- **Two bands attached in either order have the same map.** -/
theorem IsBandPair.bandMap_comp_bandMap
    (hallA : ∀ x, x ∈ PA.faces) (hcovA : ∀ y, ∃ x, y ∈ wordA x)
    (hallB : ∀ x, x ∈ PB.faces) (hcovB : ∀ y, ∃ x, y ∈ wordB x)
    (hsA : PA.spokes ≠ []) (hsB : PB.spokes ≠ []) (Y₀ : ι₀ → Center C)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (π₁ : Y₀ b ⊗ Y₀ a ⟶ 𝟙_ (Center C)) (π₂ : Y₀ d ⊗ Y₀ c ⟶ 𝟙_ (Center C)) :
    spaceCast k T (congrArg (Y₀ ∘ ·) h.discs) ∘ₗ
        hB'.bandMap k hsB (Y₀ ∘ jA) r
          (castPairing (congrArg Y₀ h.left_second) (congrArg Y₀ h.right_second) π₂) ∘ₗ
        hA.bandMap k hsA Y₀ r π₁ =
      hA'.bandMap k hsA (Y₀ ∘ jB) r
          (castPairing (congrArg Y₀ h.left_first) (congrArg Y₀ h.right_first) π₁) ∘ₗ
        hB.bandMap k hsB Y₀ r π₂ := by
  classical
  obtain rfl := h.left_first
  obtain rfl := h.right_first
  obtain rfl := h.left_second
  obtain rfl := h.right_second
  have hπ₁ : castPairing (y₁ := (Y₀ ∘ jB) a') (y₂ := (Y₀ ∘ jB) b') rfl rfl π₁ = π₁ := by
    simp [castPairing]
  have hπ₂ : castPairing (y₁ := (Y₀ ∘ jA) c') (y₂ := (Y₀ ∘ jA) d') rfl rfl π₂ = π₂ := by
    simp [castPairing]
  rw [hπ₁, hπ₂]
  refine discLabelIncl_hom_ext k U.toMap U.orientation U.base (U.colours Y₀) fun l y => ?_
  induction y using PiTensorProduct.induction_on with
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | smul_tprod s ψ =>
    simp only [map_smul]
    refine congrArg (s • ·) ?_
    have : Finite (K₀.OrdTriangle ⊕ ι₀) := Finite.of_surjective _ U.toMap.face_surjective
    let _ := Fintype.ofFinite (K₀.OrdTriangle ⊕ ι₀)
    by_cases hψ : ∀ f, ψ f ≠ 0
    swap
    · obtain ⟨f, hf⟩ := not_forall_not.1 hψ
      rw [MultilinearMap.map_coord_zero _ f hf, map_zero, map_zero, map_zero]
    have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
    let _ := Fintype.ofFinite (SimpleClass C)
    choose μA hμA using fun κ : SimpleClass C =>
      haveI : Nonempty (SimpleClass C) := ⟨κ⟩
      hA.exists_colours (Sum.elim l fun _ => κ)
    choose μB hμB using fun κ : SimpleClass C =>
      haveI : Nonempty (SimpleClass C) := ⟨κ⟩
      hB.exists_colours (Sum.elim l fun _ => κ)
    have wA := fun κ => hA.word_tube Y₀ (fun e => (Sum.elim l (fun _ => κ) e).out) _ (fun _ => rfl)
      (fun x => (μA κ x).out) fun z x hx hz => congrArg (fun S : SimpleClass C => S.out)
        (hμA κ z x hx hz)
    have wB := fun κ => hB.word_tube Y₀ (fun e => (Sum.elim l (fun _ => κ) e).out) _ (fun _ => rfl)
      (fun x => (μB κ x).out) fun z x hx hz => congrArg (fun S : SimpleClass C => S.out)
        (hμB κ z x hx hz)
    let tA := fun κ => (r.1 κ • tubeVertex U.orientation hA.ne (U.colours Y₀)
      (fun e => (Sum.elim l (fun _ => κ) e).out) rfl rfl π₁
      (ψ (Sum.inr (jB a'))) (ψ (Sum.inr (jB b')))) ≫ eqToHom (wA κ)
    let tB := fun κ => (r.1 κ • tubeVertex U.orientation hB.ne (U.colours Y₀)
      (fun e => (Sum.elim l (fun _ => κ) e).out) rfl rfl π₂
      (ψ (Sum.inr (jA c'))) (ψ (Sum.inr (jA d')))) ≫ eqToHom (wB κ)
    let eA := fun κ => (hA.exists_expansion k hsA Y₀ r l ψ _ (fun _ => rfl)
      (fun f _ _ => hψ f) κ (μA κ) (hμA κ) (tA κ)).some
    let eB := fun κ => (hB.exists_expansion k hsB Y₀ r l ψ _ (fun _ => rfl)
      (fun f _ _ => hψ f) κ (μB κ) (hμB κ) (tB κ)).some
    choose labA ZA hemA hlA hbA hkA using fun κ i =>
      hA.exists_summand Y₀ l ψ _ (fun _ => rfl) hallA hcovA κ (μA κ) (hμA κ)
        ((eA κ).label i) ((eA κ).label_eq i) ((eA κ).label_spoke i) ((eA κ).vertex i)
    choose labB ZB hemB hlB hbB hkB using fun κ i =>
      hB.exists_summand Y₀ l ψ _ (fun _ => rfl) hallB hcovB κ (μB κ) (hμB κ)
        ((eB κ).label i) ((eB κ).label_eq i) ((eB κ).label_spoke i) ((eB κ).vertex i)
    have hlA₀ : ∀ κ i z, labA κ i (T₁.toMap.edge (ιA (Sum.inl z))) = l (U.toMap.edge z) :=
      fun κ i z => by
        rw [← hA.isMerged.edge_apply (Sum.inl z)]
        exact hemA κ i (Sum.inl _)
    have hlB₀ : ∀ κ i z, labB κ i (T₂.toMap.edge (ιB (Sum.inl z))) = l (U.toMap.edge z) :=
      fun κ i z => by
        rw [← hB.isMerged.edge_apply (Sum.inl z)]
        exact hemB κ i (Sum.inl _)
    have hμB' : ∀ κ i κ' z x, x ∈ LB → ιB' z = embB' x → μB κ' x =
        Sum.elim (labA κ i) (fun _ => κ') ((tubeMap T₁.toMap T₁.base hB'.ne).edge z) :=
      fun κ i κ' => h.symm.colours_eq hB hA hB' l (labA κ i) (hlA₀ κ i) κ' (μB κ') (hμB κ')
    have hμA' : ∀ κ' i' κ z x, x ∈ LA → ιA' z = embA' x → μA κ x =
        Sum.elim (labB κ' i') (fun _ => κ) ((tubeMap T₂.toMap T₂.base hA'.ne).edge z) :=
      fun κ' i' κ => h.colours_eq hA hB hA' l (labB κ' i') (hlB₀ κ' i') κ (μA κ) (hμA κ)
    choose lab Z hem hl hb hk using fun κ i κ' i' =>
      hB'.exists_summand (Y₀ ∘ jA) (labA κ i) (ZA κ i) _ (h.symm.orientation_band hA')
        hallB hcovB κ' (μB κ') (hμB' κ i κ') ((eB κ').label i') ((eB κ').label_eq i')
        ((eB κ').label_spoke i') ((eB κ').vertex i')
    have htB : ∀ κ i κ' p, _ = tB κ' := fun κ i κ' p =>
      hA.tube_kept k (hlA₀ κ i) (hkA κ i) c' d' hB.ne hB'.ne π₂ κ' (r.1 κ') (wB κ') p
    have htA : ∀ κ' i' κ p, _ = tA κ := fun κ' i' κ p =>
      hB.tube_kept k (hlB₀ κ' i') (hkB κ' i') a' b' hA.ne hA'.ne π₁ κ (r.1 κ) (wA κ) p
    have hsymm := fun κ i κ' i' => h.summand_symm hA hB hA' hB' (κ := κ) (hlA₀ κ i) (hkA κ i)
      (hlA κ i) (hbA κ i) (hlB₀ κ' i') (hlB κ' i') (hbB κ' i') (hkB κ' i')
      (hem κ i κ' i') (hl κ i κ' i') (hb κ i κ' i') (hk κ i κ' i')
      fun x hx he => ((eA κ).label_eq i x hx).trans (hμA' κ' i' κ _ x hx he)
    simp only [LinearMap.comp_apply]
    rw [hA.bandMap_eq_sum k hsA Y₀ r π₁ l ψ _ (fun _ => rfl) μA hμA tA (fun _ _ => rfl) eA labA
        hemA hlA ZA hbA hkA,
      hB.bandMap_eq_sum k hsB Y₀ r π₂ l ψ _ (fun _ => rfl) μB hμB tB (fun _ _ => rfl) eB labB
        hemB hlB ZB hbB hkB]
    simp only [map_sum, map_smul]
    let Z' := fun κ i κ' i' f => Z κ i κ' i' f ≫ eqToHom
      (congrArg (fun Y => cellWord T.toMap T.orientation T.base (T.colours Y)
        (lab κ i κ' i') f) (congrArg (Y₀ ∘ ·) h.discs))
    refine Eq.trans (Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun i _ =>
        congrArg ((eA κ).coeff i • ·) ((congrArg (spaceCast k T (congrArg (Y₀ ∘ ·) h.discs))
          (hB'.bandMap_eq_sum k hsB (Y₀ ∘ jA) r π₂ (labA κ i) (ZA κ i) _
            (h.symm.orientation_band hA') μB (hμB' κ i) tB (htB κ i) eB (lab κ i) (hem κ i)
            (hl κ i) (Z κ i) (hb κ i) (hk κ i))).trans
          ((map_sum _ _ _).trans (Finset.sum_congr rfl fun κ' _ => (map_sum _ _ _).trans
            (Finset.sum_congr rfl fun i' _ => (map_smul _ _ _).trans (congrArg
              ((eB κ').coeff i' • ·)
              (spaceCast_discLabelIncl k _ (lab κ i κ' i') (Z κ i κ' i')))))))) ?_
    refine Eq.trans ?_ (Finset.sum_congr rfl fun κ' _ => Finset.sum_congr rfl fun i' _ =>
        congrArg ((eB κ').coeff i' • ·)
          (hA'.bandMap_eq_sum k hsA (Y₀ ∘ jB) r π₁ (labB κ' i') (ZB κ' i') _
            (h.orientation_band hB') μA (hμA' κ' i') tA (htA κ' i') eA
            (fun κ i => lab κ i κ' i') (fun κ i => (hsymm κ i κ' i').1)
            (fun κ i => (hsymm κ i κ' i').2.1) (fun κ i => Z' κ i κ' i')
            (fun κ i => (hsymm κ i κ' i').2.2.1)
            (fun κ i => (hsymm κ i κ' i').2.2.2))).symm
    exact sum_smul_sum_comm (fun κ i => (eA κ).coeff i) (fun κ' i' => (eB κ').coeff i') _

end TuraevViro.Excision
