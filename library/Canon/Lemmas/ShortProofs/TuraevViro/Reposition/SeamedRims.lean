/-
The rims of the seamed trees along joined spines.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SeamJoined
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SeamMarks
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SeamSpine
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SeamTrees

/-!
# The rims of the seamed trees along joined spines

The spine of a seamed tree is joined from that of a cylinder and that of the surface of the two
pants, whose spine is joined from theirs.  Then the upright edges run between the marks at the
seams, the spine is read on the three parts, and the band along it has the rim of the tree.

## Main results

* `IsBandIn.exists_leftJoinedRim`, `IsBandIn.exists_rightJoinedRim`: **the rims.**
-/

universe v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet Function PreAbstractSimplicialComplex TreeShape

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {n n' n₀ n₁ n₂ : ℕ} {ι ι' ι₀ ι₁ ι₂ : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
  {K₀ : PreAbstractSimplicialComplex (Fin n₀)} {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {S : _root_.TuraevViro.DiscClosure K P v} {T' : _root_.TuraevViro.DiscClosure K' P' v'}
  {S₀ : _root_.TuraevViro.DiscClosure K₀ P₀ v₀}
  {S₁ : _root_.TuraevViro.DiscClosure K₁ P₁ v₁} {S₂ : _root_.TuraevViro.DiscClosure K₂ P₂ v₂}
  {i : Fin n' → Fin n} {i₀ : Fin n₀ → Fin n} {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n}
  {Γ : Set K.OrdEdge} {Γ' : Set K'.OrdEdge} {Γ₀ : Set K₀.OrdEdge} {Γ₁ : Set K₁.OrdEdge}
  {Γ₂ : Set K₂.OrdEdge}
  {Rm κ Rm₀ κ₀ Rm₁ κ₁ Rm₂ κ₂ : Type} [Finite Rm] [Finite Rm₀] [Finite Rm₁] [Finite Rm₂]
  {Sh : BandShape C Rm κ} {Sh₀ : BandShape C Rm₀ κ₀} {Sh₁ : BandShape C Rm₁ κ₁}
  {Sh₂ : BandShape C Rm₂ κ₂}
  {Y : ι → Center C} {Y₀ : ι₀ → Center C} {Y₁ : ι₁ → Center C} {Y₂ : ι₂ → Center C}
  {j : Rm → K.Dart} {j₀ : Rm₀ → K₀.Dart} {j₁ : Rm₁ → K₁.Dart} {j₂ : Rm₂ → K₂.Dart}
  {disc : κ → ι} {σ₀ : κ₀ → ι₀} {σ₁ : κ₁ → ι₁} {σ₂ : κ₂ → ι₂}
  {pair₀ : Rm₀ → Rm₀} {pair₁ : Rm₁ → Rm₁} {pair₂ : Rm₂ → Rm₂}
  {b₀ : Rm₀} {b₁ : Rm₁} {b₂ : Rm₂}
  {F G CF CG CU : List Rm₀} {cF cG cU : κ₀} {A₁ A₂ CL CR CU₁ : List Rm₁} {cL cR cU₁ : κ₁}
  {C₀ A C₁ : List Rm₂} {d₀ d₁ : κ₂} {aU aL aR aI : ι} {c : ι'}

/-- The two seams of joined spines: apartness, the upright edges and the spine on the parts. -/
private theorem joined_seams {aA : ι₁} {bB : ι₂} {cA cB : ι₀}
    (f₀ : IsTurnPart S S₀ i₀) (f₁ : IsTurnPart S S₁ i₁) (f₂ : IsTurnPart S S₂ i₂)
    (hJ₁ : IsJoinedSpine T' Γ' i S₁ Γ₁ aA i₁ S₀ Γ₀ cA i₀)
    (hJ : IsJoinedSpine S Γ id S₂ Γ₂ bB i₂ T' Γ' c i)
    (hside : ∀ x, T'.toMap.face x = Sum.inr c →
      ∃ z, S₀.toMap.face z = Sum.inr cB ∧ Prod.map i i x.1 = Prod.map i₀ i₀ z.1)
    (hface : ∀ x z, S₀.toMap.face z = Sum.inr cB → Prod.map i i x.1 = Prod.map i₀ i₀ z.1 →
      T'.toMap.face x = Sum.inr c)
    (hm : i (v' c) = i₀ (v₀ cB)) :
    ((∀ x y, i₀ x ≠ i₁ y) ∧ (∀ x y, i₀ x ≠ i₂ y) ∧ ∀ x y, i₁ x ≠ i₂ y) ∧
      ∃ u₁ u₂ : K.Dart, u₁.1 = (i₀ (v₀ cA), i₁ (v₁ aA)) ∧ u₂.1 = (i₀ (v₀ cB), i₂ (v₂ bB)) ∧
        (∀ z, S.toMap.edge (f₀.dart z) ∈ Γ ↔ S₀.toMap.edge z ∈ offCircle S₀.toMap Γ₀ (Sum.inr cA) ∧
          S₀.toMap.edge z ∈ offCircle S₀.toMap Γ₀ (Sum.inr cB)) ∧
        (∀ z, S.toMap.edge (f₁.dart z) ∈ Γ ↔
          S₁.toMap.edge z ∈ offCircle S₁.toMap Γ₁ (Sum.inr aA)) ∧
        (∀ z, S.toMap.edge (f₂.dart z) ∈ Γ ↔
          S₂.toMap.edge z ∈ offCircle S₂.toMap Γ₂ (Sum.inr bB)) ∧
        (∀ d, S.toMap.edge d ∈ Γ → (d ∈ Set.range f₀.dart ∨ d ∈ Set.range f₁.dart ∨
          d ∈ Set.range f₂.dart) ∨ d ∈ [u₁, S.toMap.flip u₁, u₂, S.toMap.flip u₂]) ∧
        S.toMap.edge u₁ ∈ Γ ∧ S.toMap.edge u₂ ∈ Γ := by
  have hd₀₁ : ∀ x y, i₀ x ≠ i₁ y := fun x y => (hJ₁.disjoint y x).symm
  have hd₀₂ : ∀ x y, i₀ x ≠ i₂ y := fun x y e => by
    obtain ⟨z, hz⟩ := S₀.vert_surjective x
    obtain ⟨z', hz'⟩ := hJ₁.exists_right z
    exact hJ.disjoint y z'.1.1 (e.symm.trans ((congrArg i₀ hz).symm.trans
      (congrArg Prod.fst hz').symm))
  have hd₁₂ : ∀ x y, i₁ x ≠ i₂ y := fun x y e => by
    obtain ⟨z, hz⟩ := S₁.vert_surjective x
    obtain ⟨z', hz'⟩ := hJ₁.exists_left z
    exact hJ.disjoint y z'.1.1 (e.symm.trans ((congrArg i₁ hz).symm.trans
      (congrArg Prod.fst hz').symm))
  obtain ⟨y, hy⟩ := hJ₁.exists_cut
  obtain ⟨x₁, hx₁⟩ := hJ.exists_right y.swap
  obtain ⟨x₂, hx₂⟩ := hJ.exists_cut
  have hu₁ : x₁.1 = (i₀ (v₀ cA), i₁ (v₁ aA)) := hx₁.trans (congrArg Prod.swap hy)
  have hu₂ : x₂.swap.1 = (i₀ (v₀ cB), i₂ (v₂ bB)) :=
    (congrArg Prod.swap hx₂).trans (congrArg₂ Prod.mk hm rfl)
  exact ⟨⟨hd₀₁, hd₀₂, hd₁₂⟩, x₁, x₂.swap, hu₁, hu₂, seam_spine f₀ f₁ f₂ hd₀₁ hd₀₂ hd₁₂
    ⟨⟨_, (congrArg Prod.fst hu₁).symm⟩, ⟨_, (congrArg Prod.snd hu₁).symm⟩⟩
    ⟨⟨_, (congrArg Prod.fst hu₂).symm⟩, ⟨_, (congrArg Prod.snd hu₂).symm⟩⟩
    (hJ₁.edge_mem_iff_parts hJ f₀ f₁ f₂ hside hface hm hu₁ hu₂)⟩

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

/-- Off two circles, in the form of the rims. -/
private theorem offCircle_two {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)}
    {Q : Set (Fin 3 → Fin m)} {κ' α : Type} {w : α → Fin m}
    (U : _root_.TuraevViro.DiscClosure L Q w) (Δ : Set L.OrdEdge) (σ : κ' → α) (a b : κ')
    (z : L.Dart) :
    (U.toMap.edge z ∈ offCircle U.toMap Δ (Sum.inr (σ a)) ∧
        U.toMap.edge z ∈ offCircle U.toMap Δ (Sum.inr (σ b))) ↔
      U.toMap.edge z ∈ Δ ∧ ¬∃ c, (c = a ∨ c = b) ∧
        (U.toMap.face z = Sum.inr (σ c) ∨ U.toMap.face (U.toMap.flip z) = Sum.inr (σ c)) := by
  rw [edge_mem_offCircle, edge_mem_offCircle]
  constructor
  · rintro ⟨⟨hz, ha₁, ha₂⟩, -, hb₁, hb₂⟩
    refine ⟨hz, ?_⟩
    rintro ⟨c, rfl | rfl, e | e⟩
    exacts [ha₁ e, ha₂ e, hb₁ e, hb₂ e]
  · rintro ⟨hz, hne⟩
    exact ⟨⟨hz, fun e => hne ⟨a, .inl rfl, .inl e⟩, fun e => hne ⟨a, .inl rfl, .inr e⟩⟩,
      hz, fun e => hne ⟨b, .inr rfl, .inl e⟩, fun e => hne ⟨b, .inr rfl, .inr e⟩⟩

/-- Off one circle, in the form of the rims. -/
private theorem offCircle_one {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)}
    {Q : Set (Fin 3 → Fin m)} {κ' α : Type} {w : α → Fin m}
    (U : _root_.TuraevViro.DiscClosure L Q w) (Δ : Set L.OrdEdge) (σ : κ' → α) (a : κ')
    (z : L.Dart) :
    U.toMap.edge z ∈ offCircle U.toMap Δ (Sum.inr (σ a)) ↔
      U.toMap.edge z ∈ Δ ∧ ¬∃ c, c = a ∧
        (U.toMap.face z = Sum.inr (σ c) ∨ U.toMap.face (U.toMap.flip z) = Sum.inr (σ c)) := by
  rw [edge_mem_offCircle]
  simp [not_or]

include h f₀ f₁ f₂ h₀ hr₀ hp₀ h₁ hr₁ hp₁ h₂ hr₂ hp₂ hownU hownL hownR hownI haU haL haR haI hall

/-- **The rim on the left tree along joined spines.**  The inner pants are at the first leg. -/
theorem IsBandIn.exists_leftJoinedRim
    (hJ₁ : IsJoinedSpine T' Γ' i S₂ Γ₂ (σ₂ d₀) i₂ S₀ Γ₀ (σ₀ cG) i₀)
    (hJ : IsJoinedSpine S Γ id S₁ Γ₁ (σ₁ cU₁) i₁ T' Γ' c i)
    (hside : ∀ x, T'.toMap.face x = Sum.inr c →
      ∃ z, S₀.toMap.face z = Sum.inr (σ₀ cF) ∧ Prod.map i i x.1 = Prod.map i₀ i₀ z.1)
    (hface : ∀ x z, S₀.toMap.face z = Sum.inr (σ₀ cF) →
      Prod.map i i x.1 = Prod.map i₀ i₀ z.1 → T'.toMap.face x = Sum.inr c)
    (hm : i (v' c) = i₀ (v₀ (σ₀ cF))) :
    ∃ (u₁ u₂ : K.Dart) (pair : Rm → Rm) (b : Rm) (CU' AP AQ CL' AR CR' ST CI' : List Rm)
      (cs : List κ),
      (u₁.1 = (i₀ (j₀ (F.getLast hF)).1.2, i₁ (j₁ (A₁.head hA₁)).1.1) ∧
        u₂.1 = (i₀ (j₀ (G.getLast hG)).1.2, i₂ (j₂ (A.head hA)).1.1)) ∧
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
  obtain ⟨⟨hd₀₂, hd₀₁, hd₂₁⟩, u₂, u₁, hu₂, hu₁, hΓ₀, hΓ₂, hΓ₁, honly', hu₂Γ, hu₁Γ⟩ :=
    joined_seams f₀ f₂ f₁ hJ₁ hJ hside hface hm
  have hd₁₂ : ∀ x y, i₁ x ≠ i₂ y := fun x y => (hd₂₁ y x).symm
  have honly : ∀ d, S.toMap.edge d ∈ Γ → (d ∈ Set.range f₀.dart ∨ d ∈ Set.range f₁.dart ∨
      d ∈ Set.range f₂.dart) ∨ d ∈ [u₁, S.toMap.flip u₁, u₂, S.toMap.flip u₂] := fun d hd =>
    (honly' d hd).imp (Or.imp_right Or.symm) fun e => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at e ⊢
      tauto
  obtain ⟨mF, mG, -⟩ := h₀.pants_marks hr₀ hF hG
  obtain ⟨-, -, mA⟩ := h₁.pants_marks hr₁ hA₁ hr₁.ne_nil.1
  rw [← mF, ← mA] at hu₁
  rw [← mG, ← h₂.annulus_mark hr₂ hA] at hu₂
  obtain ⟨pair, b, CU', AP, AQ, CL', AR, CR', ST, CI', cs, hrim⟩ :=
    h.exists_leftSeamRim f₀ f₁ f₂ h₀ hr₀ hp₀ h₁ hr₁ hp₁ h₂ hr₂ hp₂
      (fun z => (hΓ₀ z).trans (and_comm.trans (offCircle_two S₀ Γ₀ σ₀ cF cG z)))
      (fun z => (hΓ₁ z).trans (offCircle_one S₁ Γ₁ σ₁ cU₁ z))
      (fun z => (hΓ₂ z).trans (offCircle_one S₂ Γ₂ σ₂ d₀ z))
      hd₀₁ hd₀₂ hd₁₂ hu₁Γ hu₂Γ honly hownU hownL hownR hownI haU haL haR haI hall hF hG hA₁ hA
      hu₁ hu₂
  exact ⟨u₁, u₂, pair, b, CU', AP, AQ, CL', AR, CR', ST, CI', cs, ⟨hu₁, hu₂⟩, hrim⟩

/-- **The rim on the right tree along joined spines.**  The inner pants are at the second leg. -/
theorem IsBandIn.exists_rightJoinedRim
    (hJ₁ : IsJoinedSpine T' Γ' i S₁ Γ₁ (σ₁ cU₁) i₁ S₀ Γ₀ (σ₀ cG) i₀)
    (hJ : IsJoinedSpine S Γ id S₂ Γ₂ (σ₂ d₀) i₂ T' Γ' c i)
    (hside : ∀ x, T'.toMap.face x = Sum.inr c →
      ∃ z, S₀.toMap.face z = Sum.inr (σ₀ cF) ∧ Prod.map i i x.1 = Prod.map i₀ i₀ z.1)
    (hface : ∀ x z, S₀.toMap.face z = Sum.inr (σ₀ cF) →
      Prod.map i i x.1 = Prod.map i₀ i₀ z.1 → T'.toMap.face x = Sum.inr c)
    (hm : i (v' c) = i₀ (v₀ (σ₀ cF))) :
    ∃ (u₁ u₂ : K.Dart) (pair : Rm → Rm) (b : Rm) (CU' ST CI' AP AQ CL' AR CR' : List Rm)
      (cs : List κ),
      (u₁.1 = (i₀ (j₀ (G.getLast hG)).1.2, i₁ (j₁ (A₁.head hA₁)).1.1) ∧
        u₂.1 = (i₀ (j₀ (F.getLast hF)).1.2, i₂ (j₂ (A.head hA)).1.1)) ∧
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
  obtain ⟨⟨hd₀₁, hd₀₂, hd₁₂⟩, u₁, u₂, hu₁, hu₂, hΓ₀, hΓ₁, hΓ₂, honly, hu₁Γ, hu₂Γ⟩ :=
    joined_seams f₀ f₁ f₂ hJ₁ hJ hside hface hm
  obtain ⟨mF, mG, -⟩ := h₀.pants_marks hr₀ hF hG
  obtain ⟨-, -, mA⟩ := h₁.pants_marks hr₁ hA₁ hr₁.ne_nil.1
  rw [← mG, ← mA] at hu₁
  rw [← mF, ← h₂.annulus_mark hr₂ hA] at hu₂
  obtain ⟨pair, b, CU', ST, CI', AP, AQ, CL', AR, CR', cs, hrim⟩ :=
    h.exists_rightSeamRim f₀ f₁ f₂ h₀ hr₀ hp₀ h₁ hr₁ hp₁ h₂ hr₂ hp₂
      (fun z => (hΓ₀ z).trans (and_comm.trans (offCircle_two S₀ Γ₀ σ₀ cF cG z)))
      (fun z => (hΓ₁ z).trans (offCircle_one S₁ Γ₁ σ₁ cU₁ z))
      (fun z => (hΓ₂ z).trans (offCircle_one S₂ Γ₂ σ₂ d₀ z))
      hd₀₁ hd₀₂ hd₁₂ hu₁Γ hu₂Γ honly hownU hownL hownR hownI haU haL haR haI hall hF hG hA₁ hA
      hu₁ hu₂
  exact ⟨u₁, u₂, pair, b, CU', ST, CI', AP, AQ, CL', AR, CR', cs, ⟨hu₁, hu₂⟩, hrim⟩

end ShortProofs.TuraevViroExtended
