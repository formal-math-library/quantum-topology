import Canon.CobordismLow.DimensionTwo.Proofs.Generation.AttachPath
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Extension
import Canon.CobordismSingularities.Proofs.Assembly.SumSquares

/-!
# Attached cells

Let `r : S ⟶ S'` and `i : O ⟶ D` be maps of diagrams.  For a target `C` the diagram `S'` arises
from `S` by attaching `D` along `O`, by a family of maps from `D` to `S'`, when their square is
cocartesian for `C`: a theory on `S'` is then one on `S` with, for each member of the family, an
extension from `O` to `D`.  For another pair of diagrams the notion is the same as soon as the
theories on `S` extend alike over both.

## Main definitions

* `CobordismSingularities.AreAttached C r i a`: the notion.

## Main results

* `CobordismSingularities.areAttached_iff_of_extendsOver`: another pair of diagrams.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {S S' O D O' D' : Diagram N}
  {J J' : Type} {r : S ⟶ S'} {i : O ⟶ D} {i' : O' ⟶ D'} {a : J → (D ⟶ S')}

variable (C r i a) in
/-- For the target `C` the diagram `S'` arises from `S` by attaching `D` along `O` by the maps
`a j`. -/
def AreAttached : Prop :=
  ∃ s : J → (O ⟶ S), (∀ j, s j ≫ r = i ≫ a j) ∧
    IsCocartesianFor C (sigmaDesc s) (sigmaMap fun _ : J => i) r (sigmaDesc a)

/-- The square of attached cells, with any maps on the boundary. -/
theorem AreAttached.isCocartesianFor [Mono r] (h : AreAttached C r i a) {s : J → (O ⟶ S)}
    (hs : ∀ j, s j ≫ r = i ≫ a j) :
    IsCocartesianFor C (sigmaDesc s) (sigmaMap fun _ : J => i) r (sigmaDesc a) := by
  obtain ⟨s', hs', hc⟩ := h
  obtain rfl : s = s' := funext fun j => (cancel_mono r).1 ((hs j).trans (hs' j).symm)
  exact hc

/-- **Attaching in two steps.**  After attaching a middle part by maps `b j`, the rest is attached
exactly when the whole is. -/
theorem AreAttached.comp_iff {S'' E : Diagram N} {r' : S' ⟶ S''} [Mono r] [Mono r'] {k : D ⟶ E}
    (h : AreAttached C r i a) {b : J → (E ⟶ S'')} (hb : ∀ j, a j ≫ r' = k ≫ b j) :
    AreAttached C r' k b ↔ AreAttached C (r ≫ r') (i ≫ k) b := by
  obtain ⟨s, hs, hc⟩ := h
  have hs' : ∀ j, s j ≫ r ≫ r' = (i ≫ k) ≫ b j := fun j => by
    rw [reassoc_of% hs j, hb, Category.assoc]
  have key := (hc.flip.paste_iff (t₂ := sigmaMap fun _ : J => k) (r₂ := sigmaDesc b) (b₂ := r')
    (sigma_hom_ext fun j => (hb j).symm))
  have e : sigmaMap (fun _ : J => i) ≫ sigmaMap (fun _ : J => k) = sigmaMap fun _ : J => i ≫ k :=
    sigma_hom_ext fun _ => rfl
  rw [e] at key
  exact ⟨fun h => ⟨s, hs', (key.1 (h.isCocartesianFor hb).flip).flip⟩,
    fun h => ⟨a, hb, (key.2 (h.isCocartesianFor hs').flip).flip⟩⟩

/-- A disjoint union of copies of a monomorphism is one. -/
instance mono_sigmaMap [Mono i] : Mono (sigmaMap fun _ : J => i) :=
  (NatTrans.mono_iff_mono_app _).2 fun d => (NatTrans.mono_iff_mono_app _).2 fun l =>
    (mono_iff_injective _).2 (by
      rintro ⟨j, z⟩ ⟨j', z'⟩ e
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 e
      exact congrArg (Sigma.mk j) ((mono_iff_injective _).1 inferInstance (eq_of_heq h)))

/-- When `D` arises from `O` by attaching `D'` along `O'`, the maps attach `D` exactly when they
attach `D'`. -/
theorem areAttached_iff_of_isCocartesianFor (hC : IsTarget C) {p : O' ⟶ O} {q : D' ⟶ D}
    (w : p ≫ i = i' ≫ q) (hq : IsCocartesianFor C p i' i q) [Mono r] {s : J → (O ⟶ S)}
    (hs : ∀ j, s j ≫ r = i ≫ a j) :
    AreAttached C r i a ↔ AreAttached C r i' fun j => q ≫ a j := by
  have hs' : ∀ j, (p ≫ s j) ≫ r = i' ≫ q ≫ a j := fun j => by
    rw [Category.assoc, hs, reassoc_of% w]
  have key := (isCocartesianFor_sigmaMap hC (J := J) (fun _ => w) fun _ => hq).paste_iff
    (t₂ := sigmaDesc s) (r₂ := r) (b₂ := sigmaDesc a) (sigma_hom_ext hs)
  have h₁ : sigmaMap (fun _ : J => p) ≫ sigmaDesc s = sigmaDesc fun j => p ≫ s j :=
    sigma_hom_ext fun _ => rfl
  have h₂ : sigmaMap (fun _ : J => q) ≫ sigmaDesc a = sigmaDesc fun j => q ≫ a j :=
    sigma_hom_ext fun _ => rfl
  rw [h₁, h₂] at key
  exact ⟨fun h => ⟨_, hs', key.1 (h.isCocartesianFor hs)⟩,
    fun h => ⟨s, hs, key.2 (h.isCocartesianFor hs')⟩⟩

/-- The disjoint unions of copies over equivalent index sets. -/
def sigmaEquiv (e : J' ≃ J) (O : Diagram N) :
    sigmaDiagram (fun _ : J' => O) ⟶ sigmaDiagram fun _ : J => O :=
  sigmaDesc fun j => sigmaι (X := fun _ : J => O) (e j)

instance isIso_sigmaEquiv (e : J' ≃ J) (O : Diagram N) : IsIso (sigmaEquiv e O) :=
  ⟨sigmaEquiv e.symm O,
    sigma_hom_ext fun j => congrArg (sigmaι (X := fun _ : J' => O)) (e.symm_apply_apply j),
    sigma_hom_ext fun j => congrArg (sigmaι (X := fun _ : J => O)) (e.apply_symm_apply j)⟩

/-- The same cells with other names. -/
theorem AreAttached.comp_equiv (hC : IsTarget C) (h : AreAttached C r i a) (e : J' ≃ J) :
    AreAttached C r i fun j => a (e j) := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨_, fun j => hs (e j), (isCocartesianFor_iff_of_isEquivFor (α := sigmaEquiv e O) (β := 𝟙 S)
    (ν := sigmaEquiv e D) (δ := 𝟙 S') (.of_isLocal (isLocal_of_isIso _) hC)
    (.of_isLocal (isLocal_of_isIso _) hC) (.of_isLocal (isLocal_of_isIso _) hC)
    (.of_isLocal (isLocal_of_isIso _) hC) (sigma_hom_ext fun _ => rfl) (sigma_hom_ext fun _ => rfl)
    ((Category.comp_id r).trans (Category.id_comp r).symm) (sigma_hom_ext fun _ => rfl)
    (sigma_hom_ext fun j => hs (e j)) (sigma_hom_ext hs)).2 h⟩

/-- The same cells with other names are attached as well. -/
theorem areAttached_comp_equiv_iff (hC : IsTarget C) (e : J' ≃ J) :
    AreAttached C r i (fun j => a (e j)) ↔ AreAttached C r i a :=
  ⟨fun h => by simpa using h.comp_equiv hC e.symm, fun h => h.comp_equiv hC e⟩

/-- A disjoint union over pairs is an iterated one. -/
def sigmaPairs (J X : Type) (O : Diagram N) :
    sigmaDiagram (fun _ : J × X => O) ⟶ sigmaDiagram fun _ : J => sigmaDiagram fun _ : X => O :=
  sigmaDesc fun y => sigmaι (X := fun _ : X => O) y.2 ≫
    sigmaι (X := fun _ : J => sigmaDiagram fun _ : X => O) y.1

instance isIso_sigmaPairs (J X : Type) (O : Diagram N) : IsIso (sigmaPairs J X O) :=
  ⟨sigmaDesc fun j => sigmaDesc fun x => sigmaι (X := fun _ : J × X => O) (j, x),
    sigma_hom_ext fun _ => rfl, sigma_hom_ext fun _ => sigma_hom_ext fun _ => rfl⟩

/-- When `D` arises from `O` by attaching copies of `D'` along `O'` by maps `q x`, the maps attach
`D` exactly when their restrictions along all `q x` attach `D'`. -/
theorem areAttached_iff_of_family (hC : IsTarget C) {X : Type} {p : X → (O' ⟶ O)}
    {q : X → (D' ⟶ D)} (w : ∀ x, p x ≫ i = i' ≫ q x)
    (hq : IsCocartesianFor C (sigmaDesc p) (sigmaMap fun _ : X => i') i (sigmaDesc q)) [Mono r]
    {s : J → (O ⟶ S)} (hs : ∀ j, s j ≫ r = i ≫ a j) :
    AreAttached C r i a ↔ AreAttached C r i' fun y : J × X => q y.2 ≫ a y.1 := by
  have w' : sigmaDesc p ≫ i = sigmaMap (fun _ : X => i') ≫ sigmaDesc q := sigma_hom_ext w
  refine (areAttached_iff_of_isCocartesianFor hC w' hq hs).trans ?_
  have hs' : ∀ y : J × X, (p y.2 ≫ s y.1) ≫ r = i' ≫ q y.2 ≫ a y.1 := fun y => by
    rw [Category.assoc, hs, reassoc_of% w]
  have hs'' : ∀ j, (sigmaDesc p ≫ s j) ≫ r = sigmaMap (fun _ : X => i') ≫ sigmaDesc q ≫ a j :=
    fun j => by rw [Category.assoc, hs, reassoc_of% w']
  have key := isCocartesianFor_iff_of_isEquivFor (C := C) (α := sigmaPairs J X O')
    (β := 𝟙 S) (ν := sigmaPairs J X D') (δ := 𝟙 S') (.of_isLocal (isLocal_of_isIso _) hC)
    (.of_isLocal (isLocal_of_isIso _) hC) (.of_isLocal (isLocal_of_isIso _) hC)
    (.of_isLocal (isLocal_of_isIso _) hC) (t := sigmaDesc fun y : J × X => p y.2 ≫ s y.1)
    (t' := sigmaDesc fun j => sigmaDesc p ≫ s j) (l := sigmaMap fun _ : J × X => i')
    (l' := sigmaMap fun _ : J => sigmaMap fun _ : X => i') (r := r) (r' := r)
    (b := sigmaDesc fun y : J × X => q y.2 ≫ a y.1) (b' := sigmaDesc fun j => sigmaDesc q ≫ a j)
    (sigma_hom_ext fun _ => rfl) (sigma_hom_ext fun _ => rfl)
    ((Category.comp_id r).trans (Category.id_comp r).symm) (sigma_hom_ext fun _ => rfl)
    (sigma_hom_ext hs') (sigma_hom_ext hs'')
  exact ⟨fun h => ⟨_, hs', key.2 (h.isCocartesianFor hs'')⟩,
    fun h => ⟨_, hs'', key.1 (h.isCocartesianFor hs')⟩⟩

/-- **Along a path** of maps on which the boundary stays in `S`, the maps attach cells at every
parameter or at none. -/
theorem areAttached_iff_of_path (hC : IsTarget C) [Mono r]
    {x : J → (D ⋙ tensorRight Δ[1] ⟶ S')} {v : J → (O ⋙ tensorRight Δ[1] ⟶ S)}
    (hv : ∀ j, v j ≫ r = Functor.whiskerRight i (tensorRight Δ[1]) ≫ x j)
    (s t : (Δ[1] : SSet.{0}) _⦋0⦌) :
    AreAttached C r i (fun j => insertParam D s ≫ x j) ↔
      AreAttached C r i fun j => insertParam D t ≫ x j := by
  have key : ∀ s : (Δ[1] : SSet.{0}) _⦋0⦌,
      AreAttached C r (Functor.whiskerRight i (tensorRight Δ[1])) x ↔
        AreAttached C r i fun j => insertParam D s ≫ x j := fun s => by
    have w := (insertParam_naturality i s).symm
    exact areAttached_iff_of_isCocartesianFor hC w (isCocartesianFor_flip_iff.1
      ((isCocartesianFor_iff_right (.of_isLocal (isLocal_insertParam_interval O s) hC) w.symm).2
        (.of_isLocal (isLocal_insertParam_interval D s) hC))) hv
  exact (key s).symm.trans (key t)

/-- Families of maps are maps to the space of maps out of a disjoint union. -/
theorem exists_mapSpace_sigma {X Z : Diagram N} {B : SSet.{0}} (w : J → (B ⟶ Canon.mapSpace X Z)) :
    ∃ w' : B ⟶ Canon.mapSpace (sigmaDiagram fun _ : J => X) Z,
      ∀ j, w' ≫ Canon.mapSpace.precomp (sigmaι (X := fun _ : J => X) j) Z = w j := by
  have := isIso_mapSpace_sigma (fun _ : J => X) Z
  refine ⟨Pi.lift w ≫ inv (Pi.lift fun j : J =>
    Canon.mapSpace.precomp (sigmaι (X := fun _ : J => X) j) Z), fun j => ?_⟩
  rw [← Pi.lift_π (fun j : J => Canon.mapSpace.precomp (sigmaι (X := fun _ : J => X) j) Z) j,
    Category.assoc, IsIso.inv_hom_id_assoc, Pi.lift_π]

/-- Maps to the space of maps out of a disjoint union agree when they do on its members. -/
theorem mapSpace_sigma_hom_ext {X Z : Diagram N} {B : SSet.{0}}
    {u v : B ⟶ Canon.mapSpace (sigmaDiagram fun _ : J => X) Z}
    (h : ∀ j, u ≫ Canon.mapSpace.precomp (sigmaι (X := fun _ : J => X) j) Z =
      v ≫ Canon.mapSpace.precomp (sigmaι (X := fun _ : J => X) j) Z) : u = v := by
  have := isIso_mapSpace_sigma (fun _ : J => X) Z
  refine (cancel_mono (Pi.lift fun j : J =>
    Canon.mapSpace.precomp (sigmaι (X := fun _ : J => X) j) Z)).1 (Pi.hom_ext _ _ fun j => ?_)
  rw [Category.assoc, Category.assoc, Pi.lift_π]
  exact h j

/-- **Another pair of diagrams.**  Let `D` contain what arises from `O` by attaching `D'` along
`O'`.  When maps out of that part extend to `D` over the components `T` of the maps out of `O`, and
all theories on `S` restrict to these components, the maps attach `D` exactly when they attach
`D'`. -/
theorem areAttached_iff_of_extendsOver (hC : IsTarget C) [Mono i] [Mono i'] {p : O' ⟶ O}
    {P : Diagram N} {c : O ⟶ P} {d : D' ⟶ P} (sq : IsPushout p i' c d) {γ : P ⟶ D}
    (hc : c ≫ γ = i) {T : Set (SSet.π₀ (Canon.mapSpace O (model C)))}
    (hγ : ExtendsOver C (classesOver c T) γ) [Mono r] {s : J → (O ⟶ S)}
    (hs : ∀ j, s j ≫ r = i ≫ a j) (hT : ∀ j, classesOver (s j) T = Set.univ) :
    AreAttached C r i a ↔ AreAttached C r i' fun j => d ≫ γ ≫ a j := by
  have hs' : ∀ j, (p ≫ s j) ≫ r = i' ≫ d ≫ γ ≫ a j := fun j => by
    rw [Category.assoc, hs, ← hc, Category.assoc, reassoc_of% sq.w]
  let ι (X : Diagram N) (j : J) : X ⟶ sigmaDiagram fun _ : J => X := sigmaι (X := fun _ : J => X) j
  have hι : ∀ {X Y : Diagram N} (f : J → (X ⟶ Y)) j, ι X j ≫ sigmaDesc f = f j := fun _ _ => rfl
  have hι' : ∀ {X Y : Diagram N} (f : X ⟶ Y) j, ι X j ≫ sigmaMap (fun _ => f) = f ≫ ι Y j :=
    fun _ _ => rfl
  let t := sigmaDesc s
  let t' := sigmaDesc fun j => p ≫ s j
  let l := sigmaMap fun _ : J => i
  let l' := sigmaMap fun _ : J => i'
  have sq₁ := IsPushout.of_hasPushout t l
  have sq₂ := IsPushout.of_hasPushout t' l'
  let δ : pushout t' l' ⟶ pushout t l := sq₂.desc (pushout.inl t l)
    (sigmaDesc fun j => d ≫ γ ≫ ι D j ≫ pushout.inr t l) (by
      refine sigma_hom_ext fun j => ?_
      change ι O' j ≫ t' ≫ _ = ι O' j ≫ l' ≫ _
      rw [reassoc_of% hι fun j => p ≫ s j, reassoc_of% hι' i', hι, ← reassoc_of% sq.w,
        reassoc_of% hc, ← reassoc_of% hι' i, ← sq₁.w, reassoc_of% hι s])
  have hδ₁ : pushout.inl t' l' ≫ δ = pushout.inl t l := sq₂.inl_desc _ _ _
  have hδ₂ : ∀ j, ι D' j ≫ pushout.inr t' l' ≫ δ = d ≫ γ ≫ ι D j ≫ pushout.inr t l := fun j =>
    (congrArg (ι D' j ≫ ·) (sq₂.inr_desc _ _ _)).trans (hι _ j)
  have hδ : IsEquivFor C δ := by
    refine Canon.IsWeakEquivalence.of_rlp fun A B m hm => ⟨fun {u v} e => ?_⟩
    have : Mono m := hm
    have pb := Canon.mapSpace.isPullback_precomp sq (model C)
    have pb₁ := Canon.mapSpace.isPullback_precomp sq₁ (model C)
    have pb₂ := Canon.mapSpace.isPullback_precomp sq₂ (model C)
    let vO j := v ≫ Canon.mapSpace.precomp (s j ≫ pushout.inl t' l') (model C)
    let vD j := v ≫ Canon.mapSpace.precomp (ι D' j ≫ pushout.inr t' l') (model C)
    have hv : ∀ j, vO j ≫ Canon.mapSpace.precomp p (model C) =
        vD j ≫ Canon.mapSpace.precomp i' (model C) := fun j => by
      simp only [vO, vD, Category.assoc, ← Canon.mapSpace.precomp_comp]
      rw [← reassoc_of% hι' i', ← sq₂.w, reassoc_of% hι fun j => p ≫ s j]
    let y j := pb.lift (vO j) (vD j) (hv j)
    let uD j := u ≫ Canon.mapSpace.precomp (ι D j ≫ pushout.inr t l) (model C)
    have hu : ∀ j, uD j ≫ Canon.mapSpace.precomp γ (model C) = m ≫ y j := fun j => by
      refine pb.hom_ext ?_ ?_
      · simp only [Category.assoc, y, pb.lift_fst, uD, vO, ← reassoc_of% e.w,
          ← Canon.mapSpace.precomp_comp]
        rw [hδ₁, reassoc_of% hc, ← reassoc_of% hι' i, ← sq₁.w, reassoc_of% hι s]
      · simp only [Category.assoc, y, pb.lift_snd, uD, vD, ← reassoc_of% e.w,
          ← Canon.mapSpace.precomp_comp]
        rw [hδ₂]
    have hy : ∀ j b, SSet.π₀.mk ((y j).app (op ⦋0⦌) b) ∈ classesOver c T := fun j b => by
      rw [mk_mem_classesOver, ← NatTrans.comp_app_apply, pb.lift_fst]
      simp only [vO, Canon.mapSpace.precomp_comp, ← Category.assoc]
      exact mk_mem_classesOver.1 (hT j ▸ Set.mem_univ _)
    choose w hw hw' using fun j => hγ m (uD j) (y j) (hu j) (hy j)
    obtain ⟨w', hw₂⟩ := exists_mapSpace_sigma w
    have h' : ∀ j, w' ≫ Canon.mapSpace.precomp (ι D j) (model C) = w j := hw₂
    have hW : (v ≫ Canon.mapSpace.precomp (pushout.inl t' l') (model C)) ≫
        Canon.mapSpace.precomp t (model C) = w' ≫ Canon.mapSpace.precomp l (model C) :=
      mapSpace_sigma_hom_ext fun j => by
        change _ ≫ Canon.mapSpace.precomp (ι O j) _ = _ ≫ Canon.mapSpace.precomp (ι O j) _
        simp only [Category.assoc, ← Canon.mapSpace.precomp_comp]
        rw [reassoc_of% hι s, hι' i, Canon.mapSpace.precomp_comp i, reassoc_of% h', ← hc,
          Canon.mapSpace.precomp_comp c, reassoc_of% hw', pb.lift_fst]
    refine ⟨⟨⟨pb₁.lift _ w' hW, pb₁.hom_ext ?_ ?_, pb₂.hom_ext ?_ ?_⟩⟩⟩
    · simp only [Category.assoc, pb₁.lift_fst, ← reassoc_of% e.w,
        ← Canon.mapSpace.precomp_comp, hδ₁]
    · refine mapSpace_sigma_hom_ext fun j => ?_
      simp only [Category.assoc, pb₁.lift_snd, hw₂, hw, uD, Canon.mapSpace.precomp_comp, ι]
    · simp only [Category.assoc, ← Canon.mapSpace.precomp_comp, hδ₁, pb₁.lift_fst]
    · refine mapSpace_sigma_hom_ext fun j => ?_
      simp only [Category.assoc, ← Canon.mapSpace.precomp_comp]
      change _ ≫ Canon.mapSpace.precomp (ι D' j ≫ _) _ = vD j
      rw [hδ₂, Canon.mapSpace.precomp_comp d, Canon.mapSpace.precomp_comp γ,
        Canon.mapSpace.precomp_comp (ι D j)]
      simp only [Category.assoc]
      rw [pb₁.lift_snd_assoc, reassoc_of% h' j, reassoc_of% hw', pb.lift_snd]
  let g : pushout t l ⟶ S' := sq₁.desc r (sigmaDesc a) (sigma_hom_ext hs)
  have hg : IsCocartesianFor C t l r (sigmaDesc a) ↔ IsEquivFor C g :=
    isCocartesianFor_iff_isEquivFor_gap hC sq₁ g (sq₁.inl_desc _ _ _) (sq₁.inr_desc _ _ _)
  have hg' : IsCocartesianFor C t' l' r (sigmaDesc fun j => d ≫ γ ≫ a j) ↔ IsEquivFor C (δ ≫ g) :=
    isCocartesianFor_iff_isEquivFor_gap hC sq₂ (δ ≫ g)
      (by rw [← Category.assoc, hδ₁]; exact sq₁.inl_desc _ _ _)
      (sigma_hom_ext fun j => by
        change ι D' j ≫ _ = ι D' j ≫ _
        rw [reassoc_of% hδ₂ j, hι, sq₁.inr_desc, hι])
  exact ⟨fun h => ⟨_, hs', hg'.2 (hδ.comp (hg.1 (h.isCocartesianFor hs)))⟩,
    fun h => ⟨s, hs, hg.2 (hδ.of_comp_left (hg'.1 (h.isCocartesianFor hs')))⟩⟩

end CobordismSingularities

end
