/-
The rims of bands on the two seamed trees.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SeamRims

/-!
# The rims of the seamed trees

Two pairs of pants and a cylinder are glued at two seams into a surface with four circles, the
inner pants at the left or at the right leg of the outer ones.  A band along the circles and the
three paths has the rim of the tree: the outer circle, then up the stem of the pants and round
their two legs and back, and along the path through the cylinder, in the order of the legs.  Its
segments are known as lists of sides of the bands of the three parts and the upright edges.

## Main results

* `IsBandIn.exists_leftSeamRim`, `IsBandIn.exists_rightSeamRim`: **the rims.**
-/

universe v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet Function PreAbstractSimplicialComplex TreeShape

/-- Segments that a map carries to given lists of darts are the preimages of these. -/
theorem IsSubdividedRim.segs_eq_preimages {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {Rm κ D : Type} {Sh : BandShape C Rm κ} {pair : Rm → Rm} {b : Rm} {T : TreeShape}
    {arcs segs : List (List Rm)} {cs : List κ} (hrim : IsSubdividedRim Sh pair b T arcs cs segs)
    {j : Rm → D} (hj : Function.Injective j) {φ : D → D}
    (hp : ∀ x, pair x ≠ x → φ (j x) = j (pair x)) {SD AD : List (List D)}
    (hs : segs.map (·.map j) = SD) (ha : arcs.map (·.map j) = AD) :
    haveI : Nonempty Rm := ⟨b⟩
    segs = SD.map (·.map (invFun j)) ∧ arcs = AD.map (·.map (invFun j)) ∧
      (∀ X ∈ AD, ((X.map φ).reverse).map (invFun j) =
        ((X.map (invFun j)).map pair).reverse) ∧
      ∀ X ∈ SD, (X.map (invFun j)).map j = X := by
  have : Nonempty Rm := ⟨b⟩
  have hk : ∀ x, invFun j (j x) = x := leftInverse_invFun hj
  have hkl : ∀ A : List Rm, (A.map j).map (invFun j) = A := fun A => by
    rw [List.map_map]
    exact (List.map_congr_left fun x _ => hk x).trans (List.map_id _)
  subst hs ha
  refine ⟨?_, ?_, fun X hX => ?_, fun X hX => ?_⟩
  · rw [List.map_map]
    exact ((List.map_congr_left fun A _ => hkl A).trans (List.map_id _)).symm
  · rw [List.map_map]
    exact ((List.map_congr_left fun A _ => hkl A).trans (List.map_id _)).symm
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hX
    rw [hkl, ← hrim.map_back hp hA, hkl]
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hX
    rw [hkl]

/-- The last dart of segments that end with the reverse of a segment. -/
theorem getLast?_flatten_back {D : Type*} {φ : D → D} {L : List (List D)} {A B : List D}
    (hA : A ≠ []) :
    (L ++ [((A ++ B).map φ).reverse]).flatten.getLast? = some (φ (A.head hA)) := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hA
  simp [List.getLast?_append]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {n n₀ n₁ n₂ : ℕ} {ι ι₀ ι₁ ι₂ : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₀ : PreAbstractSimplicialComplex (Fin n₀)} {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {S : _root_.TuraevViro.DiscClosure K P v} {S₀ : _root_.TuraevViro.DiscClosure K₀ P₀ v₀}
  {S₁ : _root_.TuraevViro.DiscClosure K₁ P₁ v₁} {S₂ : _root_.TuraevViro.DiscClosure K₂ P₂ v₂}
  {i₀ : Fin n₀ → Fin n} {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n}
  {Γ : Set K.OrdEdge} {Γ₀ : Set K₀.OrdEdge} {Γ₁ : Set K₁.OrdEdge} {Γ₂ : Set K₂.OrdEdge}
  {Rm κ Rm₀ κ₀ Rm₁ κ₁ Rm₂ κ₂ : Type} [Finite Rm] [Finite Rm₀] [Finite Rm₁] [Finite Rm₂]
  {Sh : BandShape C Rm κ} {Sh₀ : BandShape C Rm₀ κ₀} {Sh₁ : BandShape C Rm₁ κ₁}
  {Sh₂ : BandShape C Rm₂ κ₂}
  {Y : ι → Center C} {Y₀ : ι₀ → Center C} {Y₁ : ι₁ → Center C} {Y₂ : ι₂ → Center C}
  {j : Rm → K.Dart} {j₀ : Rm₀ → K₀.Dart} {j₁ : Rm₁ → K₁.Dart} {j₂ : Rm₂ → K₂.Dart}
  {disc : κ → ι} {σ₀ : κ₀ → ι₀} {σ₁ : κ₁ → ι₁} {σ₂ : κ₂ → ι₂}
  {pair₀ : Rm₀ → Rm₀} {pair₁ : Rm₁ → Rm₁} {pair₂ : Rm₂ → Rm₂}
  {b₀ : Rm₀} {b₁ : Rm₁} {b₂ : Rm₂}
  {F G CF CG CU : List Rm₀} {cF cG cU : κ₀} {A₁ A₂ CL CR CU₁ : List Rm₁} {cL cR cU₁ : κ₁}
  {C₀ A C₁ : List Rm₂} {d₀ d₁ : κ₂}
  {u₁ u₂ : K.Dart} {aU aL aR aI : ι}

omit [Finite Rm] [Finite Rm₁] [Finite Rm₂] in
/-- The two arcs of pants end at different points. -/
theorem IsBandIn.pants_feet_ne
    (h₀ : IsBandIn Sh₀ S₀.toMap S₀.orientation S₀.base (S₀.colours Y₀) Γ₀ j₀
      fun c => Sum.inr (σ₀ c))
    (hr₀ : IsPantsRim Sh₀ pair₀ b₀ F G CF CG CU cF cG cU) (hF : F ≠ []) (hG : G ≠ []) :
    (j₀ (F.getLast hF)).1.2 ≠ (j₀ (G.getLast hG)).1.2 := by
  obtain ⟨-, hCF, hCG, -⟩ := hr₀.ne_nil
  obtain ⟨sF, sG, -⟩ := hr₀.side
  have hR := hr₀.subdivided
  intro e
  have eF := (h₀.isNextIn_segs hR (P := []) (A := F) (A' := CF) rfl hF hCF).vert_eq
  have eG := (h₀.isNextIn_segs hR (P := [F, CF, (F.map pair₀).reverse]) (A := G) (A' := CG)
    rfl hG hCG).vert_eq
  have cF' := (h₀.isNextIn_circle sF hCF).vert_eq
  have cG' := (h₀.isNextIn_circle sG hCG).vert_eq
  have fF := h₀.face_flip_circle (c := cF) (b := CF.getLast hCF)
    (by rw [sF]; simp [List.getLast_mem hCF])
  have fG := h₀.face_flip_circle (c := cG) (b := CG.getLast hCG)
    (by rw [sG]; simp [List.getLast_mem hCG])
  have hd := S₀.disc_vertex_inj (S₀.toMap.flip (j₀ (CF.getLast hCF)))
    (S₀.toMap.flip (j₀ (CG.getLast hCG))) _ _ fF fG
    (cF'.symm.trans (eF.symm.trans (e.trans (eG.trans cG'))))
  rw [hd, fG] at fF
  have hne : cG ≠ cF := by
    have hn := hR.nodup_discs
    simp at hn
    exact fun e => hn.1.1 e.symm
  exact hne (h₀.disc_injective fF)

variable
  (h : IsBandIn Sh S.toMap S.orientation S.base (S.colours Y) Γ j fun c => Sum.inr (disc c))
  (f₀ : IsTurnPart S S₀ i₀) (f₁ : IsTurnPart S S₁ i₁) (f₂ : IsTurnPart S S₂ i₂)
  (h₀ : IsBandIn Sh₀ S₀.toMap S₀.orientation S₀.base (S₀.colours Y₀) Γ₀ j₀
    fun c => Sum.inr (σ₀ c))
  (hr₀ : IsPantsRim Sh₀ pair₀ b₀ F G CF CG CU cF cG cU)
  (hp₀ : ∀ b, pair₀ b ≠ b → S₀.toMap.flip (j₀ b) = j₀ (pair₀ b))
  (h₁ : IsBandIn Sh₁ S₁.toMap S₁.orientation S₁.base (S₁.colours Y₁) Γ₁ j₁
    fun c => Sum.inr (σ₁ c))
  (hr₁ : IsPantsRim Sh₁ pair₁ b₁ A₁ A₂ CL CR CU₁ cL cR cU₁)
  (hp₁ : ∀ b, pair₁ b ≠ b → S₁.toMap.flip (j₁ b) = j₁ (pair₁ b))
  (h₂ : IsBandIn Sh₂ S₂.toMap S₂.orientation S₂.base (S₂.colours Y₂) Γ₂ j₂
    fun c => Sum.inr (σ₂ c))
  (hr₂ : IsSubdividedRim Sh₂ pair₂ b₂ (leaf (spike (leaf nil) nil)) [A] [d₀, d₁]
    [C₀, A, C₁, (A.map pair₂).reverse])
  (hp₂ : ∀ b, pair₂ b ≠ b → S₂.toMap.flip (j₂ b) = j₂ (pair₂ b))
  (hΓ₀ : ∀ z, S.toMap.edge (f₀.dart z) ∈ Γ ↔ S₀.toMap.edge z ∈ Γ₀ ∧ ¬∃ c, (c = cF ∨ c = cG) ∧
    (S₀.toMap.face z = Sum.inr (σ₀ c) ∨ S₀.toMap.face (S₀.toMap.flip z) = Sum.inr (σ₀ c)))
  (hΓ₁ : ∀ z, S.toMap.edge (f₁.dart z) ∈ Γ ↔ S₁.toMap.edge z ∈ Γ₁ ∧ ¬∃ c, c = cU₁ ∧
    (S₁.toMap.face z = Sum.inr (σ₁ c) ∨ S₁.toMap.face (S₁.toMap.flip z) = Sum.inr (σ₁ c)))
  (hΓ₂ : ∀ z, S.toMap.edge (f₂.dart z) ∈ Γ ↔ S₂.toMap.edge z ∈ Γ₂ ∧ ¬∃ c, c = d₀ ∧
    (S₂.toMap.face z = Sum.inr (σ₂ c) ∨ S₂.toMap.face (S₂.toMap.flip z) = Sum.inr (σ₂ c)))
  (hd₀₁ : ∀ x y, i₀ x ≠ i₁ y) (hd₀₂ : ∀ x y, i₀ x ≠ i₂ y) (hd₁₂ : ∀ x y, i₁ x ≠ i₂ y)
  (hu₁Γ : S.toMap.edge u₁ ∈ Γ) (hu₂Γ : S.toMap.edge u₂ ∈ Γ)
  (honly : ∀ d, S.toMap.edge d ∈ Γ → (d ∈ Set.range f₀.dart ∨ d ∈ Set.range f₁.dart ∨
    d ∈ Set.range f₂.dart) ∨ d ∈ [u₁, S.toMap.flip u₁, u₂, S.toMap.flip u₂])
  (hownU : ∀ z, S₀.toMap.face z = Sum.inr (σ₀ cU) → ∀ w,
    ({i₀ z.1.1, i₀ z.1.2, w} : Finset (Fin n)) ∈ K.faces → w ∈ Set.range i₀)
  (hownL : ∀ z, S₁.toMap.face z = Sum.inr (σ₁ cL) → ∀ w,
    ({i₁ z.1.1, i₁ z.1.2, w} : Finset (Fin n)) ∈ K.faces → w ∈ Set.range i₁)
  (hownR : ∀ z, S₁.toMap.face z = Sum.inr (σ₁ cR) → ∀ w,
    ({i₁ z.1.1, i₁ z.1.2, w} : Finset (Fin n)) ∈ K.faces → w ∈ Set.range i₁)
  (hownI : ∀ z, S₂.toMap.face z = Sum.inr (σ₂ d₁) → ∀ w,
    ({i₂ z.1.1, i₂ z.1.2, w} : Finset (Fin n)) ∈ K.faces → w ∈ Set.range i₂)
  (haU : v aU = i₀ (v₀ (σ₀ cU))) (haL : v aL = i₁ (v₁ (σ₁ cL)))
  (haR : v aR = i₁ (v₁ (σ₁ cR))) (haI : v aI = i₂ (v₂ (σ₂ d₁)))
  (hall : ∀ a, a ∈ [aU, aL, aR, aI])
  (hF : F ≠ []) (hG : G ≠ []) (hA₁ : A₁ ≠ []) (hA : A ≠ [])

omit [Finite Rm] [Finite Rm₁] [Finite Rm₂] in
include hd₀₁ hd₀₂ hd₁₂ honly in
/-- The spine darts at the four ends of the upright edges. -/
private theorem seam_only {y₁ y₂ : Fin n₀} {z₁ : Fin n₁} {z₂ : Fin n₂} (hy : y₁ ≠ y₂)
    (hinj : Function.Injective i₀) (hu₁ : u₁.1 = (i₀ y₁, i₁ z₁)) (hu₂ : u₂.1 = (i₀ y₂, i₂ z₂)) :
    (∀ d, S.toMap.edge d ∈ Γ → d.1.1 = u₁.1.1 → d = u₁ ∨ d ∈ Set.range f₀.dart) ∧
    (∀ d, S.toMap.edge d ∈ Γ → d.1.1 = u₁.1.2 →
      d = S.toMap.flip u₁ ∨ d ∈ Set.range f₁.dart) ∧
    (∀ d, S.toMap.edge d ∈ Γ → d.1.1 = u₂.1.1 → d = u₂ ∨ d ∈ Set.range f₀.dart) ∧
    ∀ d, S.toMap.edge d ∈ Γ → d.1.1 = u₂.1.2 → d = S.toMap.flip u₂ ∨ d ∈ Set.range f₂.dart := by
  have a₁ : u₁.1.1 = i₀ y₁ := congrArg Prod.fst hu₁
  have c₁ : u₁.1.2 = i₁ z₁ := congrArg Prod.snd hu₁
  have a₂ : u₂.1.1 = i₀ y₂ := congrArg Prod.fst hu₂
  have c₂ : u₂.1.2 = i₂ z₂ := congrArg Prod.snd hu₂
  refine ⟨fun d hd e => ?_, fun d hd e => ?_, fun d hd e => ?_, fun d hd e => ?_⟩
  · rcases honly d hd with (⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩) | hd
    · exact Or.inr ⟨_, rfl⟩
    · exact absurd (e.trans a₁).symm (hd₀₁ _ _)
    · exact absurd (e.trans a₁).symm (hd₀₂ _ _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, absurd (a₁.symm.trans (e.symm.trans c₁)) (hd₀₁ _ _),
      absurd (hinj (a₁.symm.trans (e.symm.trans a₂))) hy,
      absurd (a₁.symm.trans (e.symm.trans c₂)) (hd₀₂ _ _)]
  · rcases honly d hd with (⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩) | hd
    · exact absurd (e.trans c₁) (hd₀₁ _ _)
    · exact Or.inr ⟨_, rfl⟩
    · exact absurd (e.trans c₁).symm (hd₁₂ _ _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    exacts [absurd (a₁.symm.trans (e.trans c₁)) (hd₀₁ _ _), Or.inl rfl,
      absurd (a₂.symm.trans (e.trans c₁)) (hd₀₁ _ _),
      absurd (c₁.symm.trans (e.symm.trans c₂)) (hd₁₂ _ _)]
  · rcases honly d hd with (⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩) | hd
    · exact Or.inr ⟨_, rfl⟩
    · exact absurd (e.trans a₂).symm (hd₀₁ _ _)
    · exact absurd (e.trans a₂).symm (hd₀₂ _ _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    exacts [absurd (hinj (a₁.symm.trans (e.trans a₂))) hy,
      absurd (a₂.symm.trans (e.symm.trans c₁)) (hd₀₁ _ _), Or.inl rfl,
      absurd (a₂.symm.trans (e.symm.trans c₂)) (hd₀₂ _ _)]
  · rcases honly d hd with (⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩) | hd
    · exact absurd (e.trans c₂) (hd₀₂ _ _)
    · exact absurd (e.trans c₂) (hd₁₂ _ _)
    · exact Or.inr ⟨_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    exacts [absurd (a₁.symm.trans (e.trans c₂)) (hd₀₂ _ _),
      absurd (c₁.symm.trans (e.trans c₂)) (hd₁₂ _ _),
      absurd (a₂.symm.trans (e.trans c₂)) (hd₀₂ _ _), Or.inl rfl]

omit [Finite Rm] [Finite Rm₁] [Finite Rm₂] in
include h₀ hr₀ hp₀ hΓ₀ in
/-- The round list from the outer circle through the two blocks. -/
private theorem seam_chain {BF BG : List (List K.Dart)}
    (hBF : BF.flatten.IsChain fun x y => IsNextIn S.toMap Γ y (S.toMap.flip x))
    (hBG : BG.flatten.IsChain fun x y => IsNextIn S.toMap Γ y (S.toMap.flip x))
    (hFh : BF.flatten.head? = some (f₀.dart (j₀ (F.head hF))))
    (hFl : BF.flatten.getLast? = some (S.toMap.flip (f₀.dart (j₀ (F.head hF)))))
    (hGh : BG.flatten.head? = some (f₀.dart (j₀ (G.head hG))))
    (hGl : BG.flatten.getLast? = some (S.toMap.flip (f₀.dart (j₀ (G.head hG))))) :
    ((CU.map (f₀.dart ∘ j₀) :: (BF ++ BG)).flatten.IsChain
        fun x y => IsNextIn S.toMap Γ y (S.toMap.flip x)) ∧
      ∃ hU : CU ≠ [], ∀ x, (CU.map (f₀.dart ∘ j₀) :: (BF ++ BG)).flatten.getLast? = some x →
        IsNextIn S.toMap Γ (f₀.dart (j₀ (CU.head hU))) (S.toMap.flip x) := by
  have hsub : ∀ z, S.toMap.edge (f₀.dart z) ∈ Γ → S₀.toMap.edge z ∈ Γ₀ :=
    fun z hz => ((hΓ₀ z).1 hz).1
  obtain ⟨-, hCF, hCG, hU⟩ := hr₀.ne_nil
  have hR := hr₀.subdivided
  have hbF : (F.map pair₀).reverse ≠ [] := by simp [hF]
  have hbG : (G.map pair₀).reverse ≠ [] := by simp [hG]
  have hflip : ∀ {X}, X ∈ [F, G] → ∀ (h0 : X ≠ []) (h0' : (X.map pair₀).reverse ≠ []),
      f₀.dart (S₀.toMap.flip (j₀ ((X.map pair₀).reverse.getLast h0'))) =
        f₀.dart (j₀ (X.head h0)) := by
    intro X hX h0 _
    simp only [List.getLast_reverse, List.head_map]
    rw [← hp₀ _ fun e => ?_, S₀.toMap.flip_flip]
    exact hR.notMem_map_pair (List.mem_append_left _ hX) (List.head_mem h0)
      (List.mem_map.2 ⟨_, List.mem_flatten.2 ⟨X, hX, List.head_mem h0⟩, e⟩)
  have e₁ := f₀.isNextIn (h₀.isNextIn_close hR (A := CU) (A' := F) rfl rfl hU hF)
    (h₀.exists_triangle_left _) (fun z c hz => h₀.edge_mem_disc hz) hsub
  have e₂ := h₀.link_part f₀ hR hsub (L := [F, CF]) (A' := G)
    (R := [CG, (G.map pair₀).reverse, CU]) rfl hbF hG
  have e₃ := h₀.link_part f₀ hR hsub (L := [F, CF, (F.map pair₀).reverse, G, CG]) (A' := CU)
    (R := []) rfl hbG hU
  rw [f₀.flip_dart, hflip (by simp) hF] at e₂
  rw [f₀.flip_dart, hflip (by simp) hG] at e₃
  have hne : ∀ {B : List (List K.Dart)} {x}, B.flatten.head? = some x → B.flatten ≠ [] :=
    fun e e' => by simp [e'] at e
  refine ⟨?_, hU, fun x hx => ?_⟩
  · rw [List.flatten_cons, List.flatten_append]
    refine List.isChain_append.2 ⟨h₀.turns_part f₀ hR hsub (by simp),
      List.isChain_append.2 ⟨hBF, hBG, fun x hx y hy => ?_⟩, fun x hx y hy => ?_⟩
    · rw [hFl, Option.mem_def, Option.some.injEq] at hx
      rw [hGh, Option.mem_def, Option.some.injEq] at hy
      subst hx hy
      rw [S.toMap.flip_flip]
      exact e₂
    · rw [Option.mem_def, List.getLast?_map, List.getLast?_eq_some_getLast hU, Option.map_some,
        Option.some.injEq] at hx
      rw [List.head?_append_of_ne_nil _ (hne hFh), hFh, Option.mem_def, Option.some.injEq] at hy
      subst hx hy
      show IsNextIn _ _ _ (S.toMap.flip (f₀.dart _))
      rw [f₀.flip_dart]
      exact e₁
  · rw [List.flatten_cons, List.flatten_append, ← List.append_assoc,
      List.getLast?_append_of_ne_nil _ (hne hGh), hGl, Option.some.injEq] at hx
    subst hx
    rw [S.toMap.flip_flip]
    exact e₃

include h h₀ hr₀ hp₀ h₁ hr₁ hp₁ h₂ hr₂ hp₂ hΓ₀ hΓ₁ hΓ₂ hd₀₁ hd₀₂ hd₁₂ hu₁Γ hu₂Γ honly hownU
  hownL hownR hownI haU haL haR haI hall

/-- **The rim on the left tree.**  The inner pants are at the first leg. -/
theorem IsBandIn.exists_leftSeamRim
    (hu₁ : u₁.1 = (i₀ (j₀ (F.getLast hF)).1.2, i₁ (j₁ (A₁.head hA₁)).1.1))
    (hu₂ : u₂.1 = (i₀ (j₀ (G.getLast hG)).1.2, i₂ (j₂ (A.head hA)).1.1)) :
    ∃ (pair : Rm → Rm) (b : Rm) (CU' AP AQ CL' AR CR' ST CI' : List Rm) (cs : List κ),
      IsSubdividedRim Sh pair b
        ((leaf nil).append (spike (spike (leaf nil) (spike (leaf nil) nil)) (spike (leaf nil) nil)))
        [AP, AQ, AR, ST] cs
        [CU', AP, AQ, CL', (AQ.map pair).reverse, AR, CR', (AR.map pair).reverse,
          (AP.map pair).reverse, ST, CI', (ST.map pair).reverse] ∧
      (CU'.map j = CU.map (f₀.dart ∘ j₀) ∧ AP.map j = F.map (f₀.dart ∘ j₀) ++ [u₁] ∧
        AQ.map j = A₁.map (f₁.dart ∘ j₁) ∧ CL'.map j = CL.map (f₁.dart ∘ j₁) ∧
        AR.map j = A₂.map (f₁.dart ∘ j₁) ∧ CR'.map j = CR.map (f₁.dart ∘ j₁) ∧
        ST.map j = G.map (f₀.dart ∘ j₀) ++ u₂ :: A.map (f₂.dart ∘ j₂) ∧
        CI'.map j = C₁.map (f₂.dart ∘ j₂)) ∧
      cs.map disc = [aU, aL, aR, aI] ∧
      (cs.map fun c => (Sh.side c).reverse) = [CU', CL', CR', CI'] ∧
      (j b).1 = (i₀ (j₀ (CU.head hr₀.ne_nil.2.2.2)).1.1,
        i₀ (j₀ (CU.head hr₀.ne_nil.2.2.2)).1.2) ∧
      (∀ x, pair x ≠ x → S.toMap.flip (j x) = j (pair x)) ∧
      ∀ x, pair x = x → S.colours Y (S.toMap.face (S.toMap.flip (j x))) ≠ none := by
  obtain ⟨o₁, o₁', o₂, o₂'⟩ := seam_only f₀ f₁ f₂ hd₀₁ hd₀₂ hd₁₂ honly
    (h₀.pants_feet_ne hr₀ hF hG) f₀.strictMono.injective hu₁ hu₂
  set g₀ := f₀.dart ∘ j₀
  set g₁ := f₁.dart ∘ j₁
  set g₂ := f₂.dart ∘ j₂
  set back : List K.Dart → List K.Dart := fun B => (B.map S.toMap.flip).reverse
  obtain ⟨-, hCF, hCG, hU⟩ := hr₀.ne_nil
  obtain ⟨hA₂, hL0, hR0, -⟩ := hr₁.ne_nil
  have hI0 : C₁ ≠ [] := hr₂.ne_nil C₁ (by simp)
  have hP := h₀.isChain_pantsBlock f₀ f₁ (seam₀ := fun c => c = cF ∨ c = cG) hΓ₀ hr₀.subdivided
    hp₀ (X := F) (CX := CF) (L := []) (R := [G, CG, (G.map pair₀).reverse, CU]) (by simp)
    hr₀.side.1 (Or.inl rfl) rfl hF hCF h₁ (congrArg Prod.fst hu₁) hd₀₁ o₁ o₁' hp₁ hr₁ hΓ₁ hA₁
    (congrArg Prod.snd hu₁) hu₁Γ
  have hI := h₀.isChain_axisBlock f₀ f₂ (seam₀ := fun c => c = cF ∨ c = cG) hΓ₀ hr₀.subdivided
    hp₀ (X := G) (CX := CG) (L := [F, CF, (F.map pair₀).reverse]) (R := [CU]) (by simp)
    hr₀.side.2.1 (Or.inr rfl) rfl hG hCG h₂ (congrArg Prod.fst hu₂) hd₀₂ o₂ o₂' hp₂ hr₂ hΓ₂ hA
    (congrArg Prod.snd hu₂)
  obtain ⟨hchain, hU', hclose⟩ := seam_chain f₀ h₀ hr₀ hp₀ hΓ₀ hF hG hP hI
    (by simp [List.head?_eq_some_head hF])
    ((getLast?_flatten_back (L := [_, _, _, _, _, _, _]) (A := F.map g₀) (B := [u₁])
      (by simpa using hF)).trans (by simp [g₀, List.head_map]))
    (by simp [List.head?_eq_some_head hG])
    ((getLast?_flatten_back (L := [_, _]) (A := G.map g₀) (B := u₂ :: A.map g₂)
      (by simpa using hG)).trans (by simp [g₀, List.head_map]))
  obtain ⟨pair, b, arcs, segs, cs, hrim, hsegs, harcs, ⟨hcs, hcsC⟩, hb, hpair, hself⟩ :=
    h.exists_seamRim f₀ f₁ f₂ h₀ hr₀ h₁ hr₁ h₂ hr₂ hΓ₀ hΓ₁ hΓ₂ hd₀₁ hd₀₂ hd₁₂
      ⟨⟨_, (congrArg Prod.fst hu₁).symm⟩, ⟨_, (congrArg Prod.snd hu₁).symm⟩⟩
      ⟨⟨_, (congrArg Prod.fst hu₂).symm⟩, ⟨_, (congrArg Prod.snd hu₂).symm⟩⟩
      hu₁Γ hu₂Γ honly hownU hownL hownR hownI haU haL haR haI hall (List.Perm.refl _)
      (T := (leaf nil).append
        (spike (spike (leaf nil) (spike (leaf nil) nil)) (spike (leaf nil) nil)))
      (AD := [F.map g₀ ++ [u₁], A₁.map g₁, A₂.map g₁, G.map g₀ ++ u₂ :: A.map g₂])
      (.leaf (.spike (.spike (.leaf .nil) (.spike (.leaf .nil) .nil)) (.spike (.leaf .nil) .nil)))
      (by simp [hU, hA₁, hA₂, hL0, hR0, hI0])
      (d := f₀.dart (j₀ (CU.head hU)))
      (by simp [g₀, List.head?_eq_some_head hU])
      (by
        simp only [List.map_append, hr₀.subdivided.back_part f₀ hp₀ (A := F) (by simp),
          hr₀.subdivided.back_part f₀ hp₀ (A := G) (by simp),
          hr₁.subdivided.back_part f₁ hp₁ (A := A₁) (by simp),
          hr₁.subdivided.back_part f₁ hp₁ (A := A₂) (by simp),
          hr₂.back_part f₂ hp₂ (A := A) (by simp)]
        refine List.perm_iff_count.2 fun x => ?_
        simp [g₀, g₁, g₂, List.count_cons, List.count_append]
        omega)
      hchain hclose
  obtain ⟨es, ea, hbk, hmk⟩ := hrim.segs_eq_preimages h.cutRim.injective hpair hsegs harcs
  have : Nonempty Rm := ⟨b⟩
  set k := invFun j
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at es ea hbk hmk
  obtain ⟨k₁, k₂, k₃, k₄⟩ := hbk
  obtain ⟨m₁, m₂, m₃, m₄, -, m₆, m₇, -, -, m₁₀, m₁₁, -⟩ := hmk
  refine ⟨pair, b, (CU.map g₀).map k, (F.map g₀ ++ [u₁]).map k, (A₁.map g₁).map k,
    (CL.map g₁).map k, (A₂.map g₁).map k, (CR.map g₁).map k,
    (G.map g₀ ++ u₂ :: A.map g₂).map k, (C₁.map g₂).map k, cs, ?_,
    ⟨m₁, m₂, m₃, m₄, m₆, m₇, m₁₀, m₁₁⟩, by simpa using hcs, ?_, congrArg Subtype.val hb, hpair,
    hself⟩
  · rw [← k₁, ← k₂, ← k₃, ← k₄, ← es, ← ea]
    exact hrim
  · refine List.map_injective_iff.2 (List.map_injective_iff.2 h.cutRim.injective) ?_
    rw [List.map_map]
    refine ((List.map_congr_left fun c _ => ?_).trans hcsC).trans ?_
    · exact List.map_reverse
    · exact congrArg₂ _ m₁.symm (congrArg₂ _ m₄.symm
        (congrArg₂ _ m₇.symm (congrArg₂ _ m₁₁.symm rfl)))

/-- **The rim on the right tree.**  The inner pants are at the second leg. -/
theorem IsBandIn.exists_rightSeamRim
    (hu₁ : u₁.1 = (i₀ (j₀ (G.getLast hG)).1.2, i₁ (j₁ (A₁.head hA₁)).1.1))
    (hu₂ : u₂.1 = (i₀ (j₀ (F.getLast hF)).1.2, i₂ (j₂ (A.head hA)).1.1)) :
    ∃ (pair : Rm → Rm) (b : Rm) (CU' ST CI' AP AQ CL' AR CR' : List Rm) (cs : List κ),
      IsSubdividedRim Sh pair b
        ((leaf (spike (leaf nil) nil)).append
          (spike (spike (leaf nil) (spike (leaf nil) nil)) nil))
        [ST, AP, AQ, AR] cs
        [CU', ST, CI', (ST.map pair).reverse, AP, AQ, CL', (AQ.map pair).reverse, AR, CR',
          (AR.map pair).reverse, (AP.map pair).reverse] ∧
      (CU'.map j = CU.map (f₀.dart ∘ j₀) ∧ AP.map j = G.map (f₀.dart ∘ j₀) ++ [u₁] ∧
        AQ.map j = A₁.map (f₁.dart ∘ j₁) ∧ CL'.map j = CL.map (f₁.dart ∘ j₁) ∧
        AR.map j = A₂.map (f₁.dart ∘ j₁) ∧ CR'.map j = CR.map (f₁.dart ∘ j₁) ∧
        ST.map j = F.map (f₀.dart ∘ j₀) ++ u₂ :: A.map (f₂.dart ∘ j₂) ∧
        CI'.map j = C₁.map (f₂.dart ∘ j₂)) ∧
      cs.map disc = [aU, aI, aL, aR] ∧
      (cs.map fun c => (Sh.side c).reverse) = [CU', CI', CL', CR'] ∧
      (j b).1 = (i₀ (j₀ (CU.head hr₀.ne_nil.2.2.2)).1.1,
        i₀ (j₀ (CU.head hr₀.ne_nil.2.2.2)).1.2) ∧
      (∀ x, pair x ≠ x → S.toMap.flip (j x) = j (pair x)) ∧
      ∀ x, pair x = x → S.colours Y (S.toMap.face (S.toMap.flip (j x))) ≠ none := by
  obtain ⟨o₁, o₁', o₂, o₂'⟩ := seam_only f₀ f₁ f₂ hd₀₁ hd₀₂ hd₁₂ honly
    (h₀.pants_feet_ne hr₀ hF hG).symm f₀.strictMono.injective hu₁ hu₂
  set g₀ := f₀.dart ∘ j₀
  set g₁ := f₁.dart ∘ j₁
  set g₂ := f₂.dart ∘ j₂
  set back : List K.Dart → List K.Dart := fun B => (B.map S.toMap.flip).reverse
  obtain ⟨-, hCF, hCG, hU⟩ := hr₀.ne_nil
  obtain ⟨hA₂, hL0, hR0, -⟩ := hr₁.ne_nil
  have hI0 : C₁ ≠ [] := hr₂.ne_nil C₁ (by simp)
  have hP := h₀.isChain_pantsBlock f₀ f₁ (seam₀ := fun c => c = cF ∨ c = cG) hΓ₀ hr₀.subdivided
    hp₀ (X := G) (CX := CG) (L := [F, CF, (F.map pair₀).reverse]) (R := [CU]) (by simp)
    hr₀.side.2.1 (Or.inr rfl) rfl hG hCG h₁ (congrArg Prod.fst hu₁) hd₀₁ o₁ o₁' hp₁ hr₁ hΓ₁ hA₁
    (congrArg Prod.snd hu₁) hu₁Γ
  have hI := h₀.isChain_axisBlock f₀ f₂ (seam₀ := fun c => c = cF ∨ c = cG) hΓ₀ hr₀.subdivided
    hp₀ (X := F) (CX := CF) (L := []) (R := [G, CG, (G.map pair₀).reverse, CU]) (by simp)
    hr₀.side.1 (Or.inl rfl) rfl hF hCF h₂ (congrArg Prod.fst hu₂) hd₀₂ o₂ o₂' hp₂ hr₂ hΓ₂ hA
    (congrArg Prod.snd hu₂)
  obtain ⟨hchain, hU', hclose⟩ := seam_chain f₀ h₀ hr₀ hp₀ hΓ₀ hF hG hI hP
    (by simp [List.head?_eq_some_head hF])
    ((getLast?_flatten_back (L := [_, _]) (A := F.map g₀) (B := u₂ :: A.map g₂)
      (by simpa using hF)).trans (by simp [g₀, List.head_map]))
    (by simp [List.head?_eq_some_head hG])
    ((getLast?_flatten_back (L := [_, _, _, _, _, _, _]) (A := G.map g₀) (B := [u₁])
      (by simpa using hG)).trans (by simp [g₀, List.head_map]))
  obtain ⟨pair, b, arcs, segs, cs, hrim, hsegs, harcs, ⟨hcs, hcsC⟩, hb, hpair, hself⟩ :=
    h.exists_seamRim f₀ f₁ f₂ h₀ hr₀ h₁ hr₁ h₂ hr₂ hΓ₀ hΓ₁ hΓ₂ hd₀₁ hd₀₂ hd₁₂
      ⟨⟨_, (congrArg Prod.fst hu₁).symm⟩, ⟨_, (congrArg Prod.snd hu₁).symm⟩⟩
      ⟨⟨_, (congrArg Prod.fst hu₂).symm⟩, ⟨_, (congrArg Prod.snd hu₂).symm⟩⟩
      hu₁Γ hu₂Γ honly hownU hownL hownR hownI haU haL haR haI hall
      (order := [(aU, CU.map g₀), (aI, C₁.map g₂), (aL, CL.map g₁), (aR, CR.map g₁)])
      (by
        refine List.Perm.cons _ ?_
        exact List.perm_append_comm (l₁ := [(aI, C₁.map g₂)])
          (l₂ := [(aL, CL.map g₁), (aR, CR.map g₁)]))
      (T := (leaf (spike (leaf nil) nil)).append
        (spike (spike (leaf nil) (spike (leaf nil) nil)) nil))
      (AD := [F.map g₀ ++ u₂ :: A.map g₂, G.map g₀ ++ [u₁], A₁.map g₁, A₂.map g₁])
      (.leaf (.spike (.leaf .nil) (.spike (.spike (.leaf .nil) (.spike (.leaf .nil) .nil)) .nil)))
      (by simp [hU, hA₁, hA₂, hL0, hR0, hI0])
      (d := f₀.dart (j₀ (CU.head hU)))
      (by simp [g₀, List.head?_eq_some_head hU])
      (by
        simp only [List.map_append, hr₀.subdivided.back_part f₀ hp₀ (A := F) (by simp),
          hr₀.subdivided.back_part f₀ hp₀ (A := G) (by simp),
          hr₁.subdivided.back_part f₁ hp₁ (A := A₁) (by simp),
          hr₁.subdivided.back_part f₁ hp₁ (A := A₂) (by simp),
          hr₂.back_part f₂ hp₂ (A := A) (by simp)]
        refine List.perm_iff_count.2 fun x => ?_
        simp [g₀, g₁, g₂, List.count_cons, List.count_append]
        omega)
      hchain hclose
  obtain ⟨es, ea, hbk, hmk⟩ := hrim.segs_eq_preimages h.cutRim.injective hpair hsegs harcs
  have : Nonempty Rm := ⟨b⟩
  set k := invFun j
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at es ea hbk hmk
  obtain ⟨k₁, k₂, k₃, k₄⟩ := hbk
  obtain ⟨m₁, m₂, m₃, -, m₅, m₆, m₇, -, m₉, m₁₀, -, -⟩ := hmk
  refine ⟨pair, b, (CU.map g₀).map k, (F.map g₀ ++ u₂ :: A.map g₂).map k, (C₁.map g₂).map k,
    (G.map g₀ ++ [u₁]).map k, (A₁.map g₁).map k, (CL.map g₁).map k, (A₂.map g₁).map k,
    (CR.map g₁).map k, cs, ?_, ⟨m₁, m₅, m₆, m₇, m₉, m₁₀, m₂, m₃⟩, by simpa using hcs, ?_,
    congrArg Subtype.val hb, hpair, hself⟩
  · rw [← k₁, ← k₂, ← k₃, ← k₄, ← es, ← ea]
    exact hrim
  · refine List.map_injective_iff.2 (List.map_injective_iff.2 h.cutRim.injective) ?_
    rw [List.map_map]
    refine ((List.map_congr_left fun c _ => ?_).trans hcsC).trans ?_
    · exact List.map_reverse
    · exact congrArg₂ _ m₁.symm (congrArg₂ _ m₃.symm
        (congrArg₂ _ m₇.symm (congrArg₂ _ m₁₀.symm rfl)))

end ShortProofs.TuraevViroExtended
