/-
The rim of a band on two pairs of pants and a cylinder joined at two seams.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SeamBlocks

/-!
# Rims of seamed surfaces

Three parts, two pairs of pants and a cylinder, lie in a surface, two upright edges lead from
seam circles of the first to one of the second and of the third, and a spine of the surface is
made of these edges and the spines of the parts off the seam circles.  Then the sides of a band
of the surface along it are known, and its discs are at the four circles off the seams: segments
of these sides in the order of the turns and of a tree are a subdivided rim.

## Main results

* `IsBandIn.exists_seamRim`: **the rim from segments.**
-/

universe v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet Function PreAbstractSimplicialComplex TreeShape

/-- The rest of a list without repetitions beside some of it. -/
theorem mem_rest_iff {α : Type*} {L A B : List α} (h : L.Perm (A ++ B)) (hnd : L.Nodup) {b : α}
    (hb : b ∈ L) : b ∉ A ↔ b ∈ B := by
  refine ⟨(List.mem_append.1 (h.mem_iff.1 hb)).resolve_left, fun hB hA => ?_⟩
  exact (List.nodup_append.1 (h.nodup_iff.1 hnd)).2.2 b hA b hB rfl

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
  {Rm κ Rm₀ κ₀ Rm₁ κ₁ Rm₂ κ₂ : Type}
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

open Classical in
/-- **The rim from segments**: segments that hold the sides of the parts off the seams and the
upright edges, follow each other by the turns and are arranged as the word of a tree with the
circles in the order `order` are a subdivided rim of the band, with the discs of that order. -/
theorem IsBandIn.exists_seamRim [Finite Rm] [Finite Rm₀] [Finite Rm₁] [Finite Rm₂]
    (h : IsBandIn Sh S.toMap S.orientation S.base (S.colours Y) Γ j fun c => Sum.inr (disc c))
    (f₀ : IsTurnPart S S₀ i₀) (f₁ : IsTurnPart S S₁ i₁) (f₂ : IsTurnPart S S₂ i₂)
    (h₀ : IsBandIn Sh₀ S₀.toMap S₀.orientation S₀.base (S₀.colours Y₀) Γ₀ j₀
      fun c => Sum.inr (σ₀ c))
    (hr₀ : IsPantsRim Sh₀ pair₀ b₀ F G CF CG CU cF cG cU)
    (h₁ : IsBandIn Sh₁ S₁.toMap S₁.orientation S₁.base (S₁.colours Y₁) Γ₁ j₁
      fun c => Sum.inr (σ₁ c))
    (hr₁ : IsPantsRim Sh₁ pair₁ b₁ A₁ A₂ CL CR CU₁ cL cR cU₁)
    (h₂ : IsBandIn Sh₂ S₂.toMap S₂.orientation S₂.base (S₂.colours Y₂) Γ₂ j₂
      fun c => Sum.inr (σ₂ c))
    (hr₂ : IsSubdividedRim Sh₂ pair₂ b₂ (leaf (spike (leaf nil) nil)) [A] [d₀, d₁]
      [C₀, A, C₁, (A.map pair₂).reverse])
    (hΓ₀ : ∀ z, S.toMap.edge (f₀.dart z) ∈ Γ ↔ S₀.toMap.edge z ∈ Γ₀ ∧ ¬∃ c, (c = cF ∨ c = cG) ∧
      (S₀.toMap.face z = Sum.inr (σ₀ c) ∨ S₀.toMap.face (S₀.toMap.flip z) = Sum.inr (σ₀ c)))
    (hΓ₁ : ∀ z, S.toMap.edge (f₁.dart z) ∈ Γ ↔ S₁.toMap.edge z ∈ Γ₁ ∧ ¬∃ c, c = cU₁ ∧
      (S₁.toMap.face z = Sum.inr (σ₁ c) ∨ S₁.toMap.face (S₁.toMap.flip z) = Sum.inr (σ₁ c)))
    (hΓ₂ : ∀ z, S.toMap.edge (f₂.dart z) ∈ Γ ↔ S₂.toMap.edge z ∈ Γ₂ ∧ ¬∃ c, c = d₀ ∧
      (S₂.toMap.face z = Sum.inr (σ₂ c) ∨ S₂.toMap.face (S₂.toMap.flip z) = Sum.inr (σ₂ c)))
    (hd₀₁ : ∀ x y, i₀ x ≠ i₁ y) (hd₀₂ : ∀ x y, i₀ x ≠ i₂ y) (hd₁₂ : ∀ x y, i₁ x ≠ i₂ y)
    (hu₁ : u₁.1.1 ∈ Set.range i₀ ∧ u₁.1.2 ∈ Set.range i₁)
    (hu₂ : u₂.1.1 ∈ Set.range i₀ ∧ u₂.1.2 ∈ Set.range i₂)
    (hu₁Γ : S.toMap.edge u₁ ∈ Γ) (hu₂Γ : S.toMap.edge u₂ ∈ Γ)
    (honly : ∀ d, S.toMap.edge d ∈ Γ → (d ∈ Set.range f₀.dart ∨ d ∈ Set.range f₁.dart ∨
      d ∈ Set.range f₂.dart) ∨
      d ∈ [u₁, S.toMap.flip u₁, u₂, S.toMap.flip u₂])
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
    {T : TreeShape} {SD AD : List (List K.Dart)} {order : List (ι × List K.Dart)}
    (hord : order.Perm [(aU, CU.map (f₀.dart ∘ j₀)), (aL, CL.map (f₁.dart ∘ j₁)),
      (aR, CR.map (f₁.dart ∘ j₁)), (aI, C₁.map (f₂.dart ∘ j₂))])
    (hw : T.IsSegmentWord (fun B => (B.map S.toMap.flip).reverse) SD AD (order.map Prod.snd))
    (hne : ∀ B ∈ SD, B ≠ []) {d : K.Dart} (hd : SD.flatten.head? = some d)
    (hperm : SD.flatten.Perm ((CU ++ F ++ (F.map pair₀).reverse ++ G ++
        (G.map pair₀).reverse).map (f₀.dart ∘ j₀) ++ ((A₁ ++ CL ++ (A₁.map pair₁).reverse ++ A₂ ++
        CR ++ (A₂.map pair₁).reverse).map (f₁.dart ∘ j₁) ++ ((A ++ C₁ ++
        (A.map pair₂).reverse).map (f₂.dart ∘ j₂) ++
        [u₁, S.toMap.flip u₁, u₂, S.toMap.flip u₂]))))
    (hchain : SD.flatten.IsChain fun x y => IsNextIn S.toMap Γ y (S.toMap.flip x))
    (hclose : ∀ x, SD.flatten.getLast? = some x → IsNextIn S.toMap Γ d (S.toMap.flip x)) :
    ∃ (pair : Rm → Rm) (b : Rm) (arcs segs : List (List Rm)) (cs : List κ),
      IsSubdividedRim Sh pair b T arcs cs segs ∧ segs.map (·.map j) = SD ∧
      arcs.map (·.map j) = AD ∧ (cs.map disc = order.map Prod.fst ∧
        (cs.map fun c => ((Sh.side c).map j).reverse) = order.map Prod.snd) ∧ j b = d ∧
      (∀ x, pair x ≠ x → S.toMap.flip (j x) = j (pair x)) ∧
      ∀ x, pair x = x → S.colours Y (S.toMap.face (S.toMap.flip (j x))) ≠ none := by
  set g₀ := f₀.dart ∘ j₀ with hg₀
  set g₁ := f₁.dart ∘ j₁ with hg₁
  set g₂ := f₂.dart ∘ j₂ with hg₂
  set back : List K.Dart → List K.Dart := fun B => (B.map S.toMap.flip).reverse with hback
  obtain ⟨sF, sG, sU⟩ := hr₀.side
  obtain ⟨sL, sR, sU₁⟩ := hr₁.side
  obtain ⟨-, hL0, hR0, hU₁0⟩ := hr₁.ne_nil
  obtain ⟨sC₀, sC₁⟩ : Sh₂.side d₀ = C₀.reverse ∧ Sh₂.side d₁ = C₁.reverse := by
    have hw₂ := hr₂.segWord
    simp only [List.map_cons, List.map_nil] at hw₂
    rcases hw₂ with _ | hr
    refine ⟨(List.reverse_reverse _).symm, ?_⟩
    generalize e : [A, C₁, (A.map pair₂).reverse] = W at hr
    generalize e' : [(Sh₂.side d₁).reverse] = Cs at hr
    generalize eA : [A] = As at hr
    cases hr with
    | spike ha hr' =>
      cases ha with
      | leaf hn =>
        cases hn
        cases hr'
        simp only [List.nil_append, List.cons_append, List.cons.injEq, and_true] at e e'
        rw [e.2.1, ← e', List.reverse_reverse]
  -- the four circles
  have hcirc : ∀ p ∈ order, walk S.toMap (S.base.1 (Sum.inr p.1)) = back p.2 := by
    intro p hp
    have := hord.mem_iff.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl
    exacts [h₀.circle_part f₀ sU hr₀.ne_nil.2.2.2 hownU haU,
      h₁.circle_part f₁ sL hL0 hownL haL, h₁.circle_part f₁ sR hR0 hownR haR,
      h₂.circle_part f₂ sC₁ (hr₂.ne_nil C₁ (by simp)) hownI haI]
  have hfst : ∀ a, a ∈ order.map Prod.fst := fun a => by
    rw [(hord.map _).mem_iff]
    exact hall a
  have hdisc : ∀ x a, S.toMap.face x = Sum.inr a →
      x ∈ Set.range f₀.dart ∨ x ∈ Set.range f₁.dart ∨ x ∈ Set.range f₂.dart := by
    intro x a hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hfst a)
    have hmem : x ∈ walk S.toMap (S.base.1 (Sum.inr p.1)) := by
      rw [mem_walk_iff, S.base.2, hx]
    rw [hcirc p hp, hback, List.mem_reverse, List.mem_map] at hmem
    obtain ⟨y, hy, rfl⟩ := hmem
    have := hord.mem_iff.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl <;> obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    exacts [Or.inl ⟨_, (f₀.flip_dart _).symm⟩, Or.inr (Or.inl ⟨_, (f₁.flip_dart _).symm⟩),
      Or.inr (Or.inl ⟨_, (f₁.flip_dart _).symm⟩), Or.inr (Or.inr ⟨_, (f₂.flip_dart _).symm⟩)]
  -- the sides of the parts off the seams
  set KR := CU ++ F ++ (F.map pair₀).reverse ++ G ++ (G.map pair₀).reverse with hKR
  set KP := A₁ ++ CL ++ (A₁.map pair₁).reverse ++ A₂ ++ CR ++ (A₂.map pair₁).reverse with hKP
  set KI := A ++ C₁ ++ (A.map pair₂).reverse with hKI
  have hR := hr₀.subdivided
  have hP := hr₁.subdivided
  have hperm₀ : List.Perm [F, CF, (F.map pair₀).reverse, G, CG, (G.map pair₀).reverse,
      CU].flatten ((CF ++ CG) ++ KR) := by
    refine List.perm_iff_count.2 fun x => ?_
    simp only [hKR, List.flatten_cons, List.flatten_nil, List.count_append, List.count_nil]
    omega
  have hperm₁ : List.Perm [A₁, CL, (A₁.map pair₁).reverse, A₂, CR, (A₂.map pair₁).reverse,
      CU₁].flatten (CU₁ ++ KP) := by
    refine List.perm_iff_count.2 fun x => ?_
    simp only [hKP, List.flatten_cons, List.flatten_nil, List.count_append, List.count_nil]
    omega
  have hperm₂ : List.Perm [C₀, A, C₁, (A.map pair₂).reverse].flatten (C₀ ++ KI) := by
    simp [hKI, List.append_assoc]
  have hkept₀ : ∀ b, (∀ c, (c = cF ∨ c = cG) → b ∉ Sh₀.side c) ↔ b ∈ KR := fun b => by
    rw [← mem_rest_iff hperm₀ hR.nodup_flatten (hR.cover b)]
    simp [sF, sG]
  have hkept₁ : ∀ b, (∀ c, c = cU₁ → b ∉ Sh₁.side c) ↔ b ∈ KP := fun b => by
    rw [← mem_rest_iff hperm₁ hP.nodup_flatten (hP.cover b)]
    simp [sU₁]
  have hkept₂ : ∀ b, (∀ c, c = d₀ → b ∉ Sh₂.side c) ↔ b ∈ KI := fun b => by
    rw [← mem_rest_iff hperm₂ hr₂.nodup_flatten (hr₂.cover b)]
    simp [sC₀]
  have hk₀ := h₀.kept_part f₀ hΓ₀ (seam := fun c => c = cF ∨ c = cG) fun c hc => by
    rcases hr₀.covered c with rfl | rfl | rfl
    exacts [absurd (Or.inl rfl) hc, absurd (Or.inr rfl) hc, hownU]
  have hk₁ := h₁.kept_part f₁ hΓ₁ (seam := fun c => c = cU₁) fun c hc => by
    rcases hr₁.covered c with rfl | rfl | rfl
    exacts [hownL, hownR, absurd rfl hc]
  have hk₂ := h₂.kept_part f₂ hΓ₂ (seam := fun c => c = d₀) fun c hc => by
    have := hr₂.covered c
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    exacts [absurd rfl hc, hownI]
  -- the upright edges lie in no part
  have hups : ∀ x ∈ [u₁, S.toMap.flip u₁, u₂, S.toMap.flip u₂],
      x ∉ Set.range f₀.dart ∧ x ∉ Set.range f₁.dart ∧ x ∉ Set.range f₂.dart := by
    obtain ⟨⟨p, hp⟩, q, hq⟩ := hu₁
    obtain ⟨⟨p', hp'⟩, q', hq'⟩ := hu₂
    have hflip : ∀ z, (S.toMap.flip z).1 = (z.1.2, z.1.1) := fun _ => rfl
    intro x hx
    refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨z, rfl⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff, hflip,
        IsTurnPart.dart_val, Prod.ext_iff] at hx
    · rcases hx with e | e | e | e
      exacts [hd₀₁ _ _ (e.2.trans hq.symm), hd₀₁ _ _ (e.1.trans hq.symm),
        hd₀₂ _ _ (e.2.trans hq'.symm), hd₀₂ _ _ (e.1.trans hq'.symm)]
    · rcases hx with e | e | e | e
      exacts [hd₀₁ _ _ (hp.trans e.1.symm), hd₀₁ _ _ (hp.trans e.2.symm),
        hd₀₁ _ _ (hp'.trans e.1.symm), hd₀₁ _ _ (hp'.trans e.2.symm)]
    · rcases hx with e | e | e | e
      exacts [hd₀₂ _ _ (hp.trans e.1.symm), hd₀₂ _ _ (hp.trans e.2.symm),
        hd₀₂ _ _ (hp'.trans e.1.symm), hd₀₂ _ _ (hp'.trans e.2.symm)]
  have hne₁₂ : u₁ ≠ u₂ ∧ u₁ ≠ S.toMap.flip u₂ ∧ S.toMap.flip u₁ ≠ u₂ := by
    obtain ⟨⟨p, hp⟩, q, hq⟩ := hu₁
    obtain ⟨⟨p', hp'⟩, q', hq'⟩ := hu₂
    exact ⟨fun e => hd₁₂ _ _ (hq.trans ((congrArg (fun z => z.1.2) e).trans hq'.symm)),
      fun e => hd₀₂ _ _ (hp.trans ((congrArg (fun z => z.1.1) e).trans hq'.symm)),
      fun e => hd₀₁ _ _ (hp'.trans ((congrArg (fun z => z.1.1) e).symm.trans hq.symm))⟩
  have hnd : SD.flatten.Nodup := by
    rw [hperm.nodup_iff]
    have hgR : (KR.map g₀).Nodup := (List.nodup_append.1 (hperm₀.nodup_iff.1
      hR.nodup_flatten)).2.1.map (f₀.dart_injective.comp h₀.cutRim.injective)
    have hgP : (KP.map g₁).Nodup := (List.nodup_append.1 (hperm₁.nodup_iff.1
      hP.nodup_flatten)).2.1.map (f₁.dart_injective.comp h₁.cutRim.injective)
    have hgI : (KI.map g₂).Nodup := (List.nodup_append.1 (hperm₂.nodup_iff.1
      hr₂.nodup_flatten)).2.1.map (f₂.dart_injective.comp h₂.cutRim.injective)
    have hu : [u₁, S.toMap.flip u₁, u₂, S.toMap.flip u₂].Nodup := by
      obtain ⟨e₁, e₂, e₃⟩ := hne₁₂
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨(S.toMap.flip_ne u₁).symm, e₁, e₂⟩,
        ⟨e₃, fun e => e₁ (S.toMap.flip.injective e)⟩, (S.toMap.flip_ne u₂).symm⟩
    refine List.nodup_append.2 ⟨hgR, List.nodup_append.2 ⟨hgP, List.nodup_append.2 ⟨hgI, hu,
      ?_⟩, ?_⟩, ?_⟩
    · rintro x hx y hy rfl
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact (hups _ hy).2.2 ⟨_, rfl⟩
    · rintro x hx y hy rfl
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨b', -, e⟩ := List.mem_map.1 hy
        exact hd₁₂ _ _ (congrArg (fun z => z.1.1) e).symm
      · exact (hups _ hy).2.1 ⟨_, rfl⟩
    · rintro x hx y hy rfl
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨b', -, e⟩ := List.mem_map.1 hy
        exact hd₀₁ _ _ (congrArg (fun z => z.1.1) e).symm
      · rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨b', -, e⟩ := List.mem_map.1 hy
          exact hd₀₂ _ _ (congrArg (fun z => z.1.1) e).symm
        · exact (hups _ hy).1 ⟨_, rfl⟩
  -- the sides of the band
  have hrange : ∀ x, (S.colours Y (S.toMap.face x) = none ∧ S.toMap.edge x ∈ Γ) ↔
      x ∈ SD.flatten := by
    intro x
    rw [hperm.mem_iff]
    have hnone : S.colours Y (S.toMap.face x) = none ↔ ∃ t, S.toMap.face x = Sum.inl t := by
      rcases S.toMap.face x with t | a <;> simp [_root_.TuraevViro.DiscClosure.colours]
    rw [hnone]
    simp only [List.mem_append, List.mem_map]
    constructor
    · rintro ⟨ht, hΓ⟩
      rcases honly x hΓ with (⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩) | hx
      · obtain ⟨b, hb, rfl⟩ := (hk₀ z).1 ⟨ht, hΓ⟩
        exact Or.inl ⟨b, (hkept₀ b).1 hb, rfl⟩
      · obtain ⟨b, hb, rfl⟩ := (hk₁ z).1 ⟨ht, hΓ⟩
        exact Or.inr (Or.inl ⟨b, (hkept₁ b).1 hb, rfl⟩)
      · obtain ⟨b, hb, rfl⟩ := (hk₂ z).1 ⟨ht, hΓ⟩
        exact Or.inr (Or.inr (Or.inl ⟨b, (hkept₂ b).1 hb, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr hx))
    · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | hx)
      · exact (hk₀ _).2 ⟨b, (hkept₀ b).2 hb, rfl⟩
      · exact (hk₁ _).2 ⟨b, (hkept₁ b).2 hb, rfl⟩
      · exact (hk₂ _).2 ⟨b, (hkept₂ b).2 hb, rfl⟩
      · refine ⟨?_, ?_⟩
        · rcases hf : S.toMap.face x with t | a
          · exact ⟨t, rfl⟩
          · obtain ⟨e₀, e₁, e₂⟩ := hups x hx
            rcases hdisc x a hf with e | e | e
            exacts [absurd e e₀, absurd e e₁, absurd e e₂]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          exacts [hu₁Γ, by rw [S.toMap.edge_flip_eq]; exact hu₁Γ, hu₂Γ,
            by rw [S.toMap.edge_flip_eq]; exact hu₂Γ]
  -- the discs of the band in the order
  obtain ⟨cs, hcs⟩ : ∃ cs : List κ, cs.map disc = order.map Prod.fst := by
    have hr : order.map Prod.fst ∈ Set.range (List.map disc) := by
      rw [Set.range_list_map]
      intro a _
      obtain ⟨c, hc⟩ := h.exists_disc (Sum.inr a)
        (by simp [_root_.TuraevViro.DiscClosure.colours])
      exact ⟨c, Sum.inr_injective hc⟩
    exact hr
  have hcsall : ∀ c, c ∈ cs := fun c => by
    obtain ⟨c', hc', e⟩ := List.mem_map.1 (hcs.symm ▸ hfst (disc c))
    rwa [← h.disc_injective (congrArg Sum.inr e : (Sum.inr (disc c') : _ ⊕ ι) = Sum.inr (disc c))]
  have hcsC : (cs.map fun c => ((Sh.side c).map j).reverse) = order.map Prod.snd := by
    let H : ι → List K.Dart := fun a =>
      ((walk S.toMap (S.base.1 (Sum.inr a))).map S.toMap.flip).reverse
    calc (cs.map fun c => ((Sh.side c).map j).reverse) = (cs.map disc).map H := by
          rw [List.map_map]
          refine List.map_congr_left fun c _ => ?_
          simp only [Function.comp_apply, H, ← h.side_eq c, List.map_map]
          exact congrArg List.reverse (List.map_congr_left fun b _ => (S.toMap.flip_flip _).symm)
      _ = order.map Prod.snd := by
          rw [hcs, List.map_map]
          refine List.map_congr_left fun p hp => ?_
          simp only [Function.comp_apply, H, hcirc p hp, hback, List.map_reverse,
            List.reverse_reverse,
            List.map_map]
          exact (List.map_congr_left fun y _ => S.toMap.flip_flip y).trans (List.map_id _)
  have hw' := hw
  rw [← hcsC] at hw'
  obtain ⟨pair, b, arcs, segs, hrim, hsegs, harcs, hb, hpair, hself⟩ :=
    h.exists_subdividedRim hcsall hw' hne hd hnd hrange hchain hclose
  exact ⟨pair, b, arcs, segs, cs, hrim, hsegs, harcs, ⟨hcs, hcsC⟩, hb, hpair, hself⟩

end ShortProofs.TuraevViroExtended
