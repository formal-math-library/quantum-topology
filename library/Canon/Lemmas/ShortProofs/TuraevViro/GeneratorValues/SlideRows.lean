/-
The value of a slide seen on two subdivided rims, in the row of the discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreeSwap
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlatSlide
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.RimOrder
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlideRim

/-!
# A slide read in the row of the discs

The rims of two bands on a sphere run around trees that differ by a slide of an arc `AQ` onto a
chord `CH`, and have the other paths and the discs in common.  On the image of the cylinder
operator their tree values, passed to the row of the colours of the discs, are equal up to the
weights of the inner vertices of `AQ` and `CH`.  In both lists the circles come first.

## Main results

* `exists_slide_rows`: **the value of the slide.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet TreeShape
open TuraevViro.Excision (leftDualColours)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {Γ Γ₁ Γ₂ : Set E}
  {o : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  {Rm₁ κ₁ Rm₂ κ₂ : Type t} [Finite Rm₁] [Fintype κ₁] [Finite Rm₂] [Fintype κ₂]
  [Nonempty κ₁] [Nonempty κ₂]
  {S₁ : BandShape C Rm₁ κ₁} {S₂ : BandShape C Rm₂ κ₂} {j₁ : Rm₁ → D} {j₂ : Rm₂ → D}
  {disc₁ : κ₁ → F} {disc₂ : κ₂ → F} {pair₁ : Rm₁ → Rm₁} {pair₂ : Rm₂ → Rm₂} {b₁ : Rm₁} {b₂ : Rm₂}

/-- The listed sides of paths with one image have one image. -/
theorem map_flatten_tail_reverse {R₁ R₂ X : Type*} {f : R₁ → X} {g : R₂ → X}
    {L₁ : List (List R₁)} {L₂ : List (List R₂)} (h : L₁.map (·.map f) = L₂.map (·.map g)) :
    (L₁.map fun A => A.tail.reverse).flatten.map f =
      (L₂.map fun A => A.tail.reverse).flatten.map g := by
  have := congrArg (fun L => (List.map (fun A => A.tail.reverse) L).flatten) h
  simpa only [List.map_map, List.map_flatten, Function.comp_def, List.map_tail, List.map_reverse]
    using this

/-- An orientation that is true on a set of darts without two opposite ones. -/
theorem exists_orientation_of_set (o : Orientation M) (P : Set D) (h : ∀ x ∈ P, M.flip x ∉ P) :
    ∃ p : Orientation M, ∀ x ∈ P, p.1 x = true := by
  classical
  refine ⟨⟨fun z => if z ∈ P then true else if M.flip z ∈ P then false else o.1 z, fun z => ?_⟩,
    fun x hx => if_pos hx⟩
  by_cases hz : z ∈ P
  · simp [hz, h z hz, M.flip_flip]
  · by_cases hz' : M.flip z ∈ P
    · simp [hz, hz']
    · simp [hz, hz', o.2 z, M.flip_flip]

open Classical in
/-- **The value of the slide.**  The first band has the arc `AQ` after `AP`, the second the chord
`CH` and after it `AP`. -/
theorem exists_slide_rows
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (w : k)
    (hf : IsFullSpine M {f | Y f = none} Γ)
    (hconn : ∀ d d', M.component d = M.component d')
    (hχ : ∀ d, M.componentEulerChar (M.component d) = 2)
    (hjoin : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w)
    (hloop : ∀ d, M.vert d ≠ M.vert (M.flip d))
    (h₁ : IsBandIn S₁ M o base Y Γ₁ j₁ disc₁) (hs₁ : h₁.cutRim.IsCutSphere k C o base)
    (hp₁ : ∀ b, pair₁ b ≠ b → M.flip (j₁ b) = j₁ (pair₁ b))
    (hp₁' : ∀ b, pair₁ b = b → Y (M.face (M.flip (j₁ b))) ≠ none)
    (h₂ : IsBandIn S₂ M o base Y Γ₂ j₂ disc₂) (hs₂ : h₂.cutRim.IsCutSphere k C o base)
    (hp₂ : ∀ b, pair₂ b ≠ b → M.flip (j₂ b) = j₂ (pair₂ b))
    (hp₂' : ∀ b, pair₂ b = b → Y (M.face (M.flip (j₂ b))) ≠ none)
    {q a r₀ c : TreeShape} {Wq W₁ aq R : List (List Rm₁)} {AP AQ : List Rm₁} {cs₁ : List κ₁}
    {segs₁ : List (List Rm₁)}
    (hrim₁ : IsSubdividedRim S₁ pair₁ b₁ (q.append (spike (spike a r₀) c)) (aq ++ AP :: AQ :: R)
      cs₁ segs₁)
    (hsegs₁ : segs₁ = Wq ++ AP :: W₁) (hWq : Wq.length = q.len 0) (hq : q.len 0 ≠ 0)
    {Vq W₂ aq' R₁' R₂' : List (List Rm₂)} {AP' CH : List Rm₂} {cs₂ : List κ₂}
    {segs₂ : List (List Rm₂)}
    (hrim₂ : IsSubdividedRim S₂ pair₂ b₂ (q.append (spike a (spike r₀ c)))
      (aq' ++ CH :: (R₁' ++ AP' :: R₂')) cs₂ segs₂)
    (hsegs₂ : segs₂ = Vq ++ CH :: W₂) (hVq : Vq.length = q.len 0)
    (hpaths : (aq ++ AP :: R).map (·.map j₁) = (aq' ++ AP' :: (R₁' ++ R₂')).map (·.map j₂))
    (hdiscs : cs₂.map disc₂ = cs₁.map disc₁) (hP : AP ≠ []) (hQ : AQ ≠ []) (hL : CH ≠ [])
    (hlong : AP.tail ≠ [])
    (hsub₁ : Γ₁ ⊆ Γ) (hsub₂ : Γ₂ ⊆ Γ)
    (hΓ : ∀ x, M.edge x ∈ Γ ↔ M.edge x ∈ Γ₁ ∨ x ∈ CH.map j₂ ∨ M.flip x ∈ CH.map j₂)
    (hΓ₂ : ∀ x, M.edge x ∈ Γ₂ ↔ M.edge x ∈ Γ ∧ x ∉ AQ.map j₁ ∧ M.flip x ∉ AQ.map j₁)
    (hCH : ∀ b ∈ CH, M.edge (j₂ b) ∉ Γ₁)
    (hoff : ∀ b ∈ CH.tail, ¬OnSpine M Γ₁ (M.vert (j₂ b)))
    (hvL : M.vert (j₂ (CH.head hL)) ≠ M.vert (M.flip (j₂ (CH.getLast hL))))
    (hvQ : M.vert (j₁ (AQ.head hQ)) ≠ M.vert (M.flip (j₁ (AQ.getLast hQ))))
    (hjP : IsNextIn M Γ (j₁ (AP.head hP)) (j₂ (CH.head hL)))
    (hjQ : IsNextIn M Γ (j₁ (AQ.head hQ)) (M.flip (j₁ (AP.getLast hP))))
    (hjL : IsNextIn M Γ (M.flip (j₂ (CH.getLast hL))) (M.flip (j₁ (AQ.getLast hQ))))
    {x : extendedStateSpace k C M o base Y}
    (hx : x ∈ LinearMap.range (TuraevViro.cylinderOperator k M o base Y r)) :
    ∃ (sgn₁ : Rm₁ → Bool) (σ₁ τ₁ : Rm₁ → Rm₁) (d₁ : Rm₁ → κ₁) (l₁ : List Rm₁)
      (sgn₂ : Rm₂ → Bool) (σ₂ τ₂ : Rm₂ → Rm₂) (d₂ : Rm₂ → κ₂) (l₂ : List Rm₂),
      sgn₁ = rimSign pair₁ (aq ++ AP :: AQ :: R) ∧
      sgn₂ = rimSign pair₂ (aq' ++ CH :: (R₁' ++ AP' :: R₂')) ∧
      l₁ = ((cs₁.map fun i => (S₁.side i).reverse).map fun A => A.tail.reverse).flatten ++
        ((AQ :: (aq ++ AP :: R)).map fun A => A.tail.reverse).flatten ∧
      l₂ = ((cs₂.map fun i => (S₂.side i).reverse).map fun A => A.tail.reverse).flatten ++
        ((CH :: (aq' ++ AP' :: (R₁' ++ R₂'))).map fun A => A.tail.reverse).flatten ∧
      IsTreePathShape { S₁ with sign := sgn₁ } pair₁ l₁ b₁ (q.append (spike (spike a r₀) c))
        σ₁ τ₁ d₁ ∧
      IsTreePathShape { S₂ with sign := sgn₂ } pair₂ l₂ b₂ (q.append (spike a (spike r₀ c)))
        σ₂ τ₂ d₂ ∧
      ((q.append (spike (spike a r₀) c)).leaves σ₁ b₁).map d₁ = cs₁ ∧
      ((q.append (spike a (spike r₀ c))).leaves σ₂ b₂).map d₂ = cs₂ ∧
      let z₁ := fun b => treeColour (leftDualColours (fun i => some (S₁.colour i)) (d₁ b))
      let z₂ := fun b => treeColour (leftDualColours (fun i => some (S₂.colour i)) (d₂ b))
      ∃ (f₁ : 𝟙_ C ⟶ ((q.append (spike (spike a r₀) c)).block σ₁ z₁ b₁).1)
        (f₂ : 𝟙_ C ⟶ ((q.append (spike a (spike r₀ c))).block σ₂ z₂ b₂).1)
        (e : ((q.append (spike (spike a r₀) c)).leaves σ₁ b₁).map z₁ =
          ((q.append (spike a (spike r₀ c))).leaves σ₂ b₂).map z₂),
        IsBandTreeValue k r w S₁ pair₁ b₁ sgn₁ l₁ (q.append (spike (spike a r₀) c))
            (fun g θ => h₁.bandFunctional hs₁ g θ r.1 w x) _ f₁ ∧
          IsBandTreeValue k r w S₂ pair₂ b₂ sgn₂ l₂ (q.append (spike a (spike r₀ c)))
            (fun g θ => h₂.bandFunctional hs₂ g θ r.1 w x) _ f₂ ∧
          w ^ CH.tail.length • (f₂ ≫ (flatIso σ₂ z₂ (q.append (spike a (spike r₀ c))) b₂).hom.f) =
            w ^ AQ.tail.length • (f₁ ≫ ((flatIso σ₁ z₁ (q.append (spike (spike a r₀) c)) b₁).hom ≫
              eqToHom (congrArg (listObj id) e)).f) := by
  set circ₁ := cs₁.map fun i => (S₁.side i).reverse with hcirc₁
  set circ₂ := cs₂.map fun i => (S₂.side i).reverse with hcirc₂
  set arcs₁ := aq ++ AP :: AQ :: R with harcs₁
  set arcs₂ := aq' ++ CH :: (R₁' ++ AP' :: R₂') with harcs₂
  set L₁ := circ₁ ++ (aq ++ AP :: R) with hL₁def
  set L₂ := circ₂ ++ (aq' ++ AP' :: (R₁' ++ R₂')) with hL₂def
  have hperm₁ : (AQ :: L₁).Perm (rimPaths S₁ arcs₁ cs₁) := List.perm_iff_count.2 fun A => by
    simp only [L₁, rimPaths, arcs₁, circ₁, List.count_cons, List.count_append]
    omega
  have hperm₂ : (CH :: L₂).Perm (rimPaths S₂ arcs₂ cs₂) := List.perm_iff_count.2 fun A => by
    simp only [L₂, rimPaths, arcs₂, circ₂, List.count_cons, List.count_append]
    omega
  have hAQ : AQ ∈ rimPaths S₁ arcs₁ cs₁ := hperm₁.mem_iff.1 List.mem_cons_self
  have hAP : AP ∈ rimPaths S₁ arcs₁ cs₁ := List.mem_append_left _ (by simp [arcs₁])
  have hCH' : CH ∈ rimPaths S₂ arcs₂ cs₂ := hperm₂.mem_iff.1 List.mem_cons_self
  have hAQa : AQ ∈ arcs₁ := by simp [arcs₁]
  have hCHa : CH ∈ arcs₂ := by simp [arcs₂]
  have hperl₁ : ((AQ :: L₁).map fun A => A.tail.reverse).flatten.Perm
      (rimSides S₁ arcs₁ cs₁) := (hperm₁.map _).flatten
  have hperl₂ : ((CH :: L₂).map fun A => A.tail.reverse).flatten.Perm
      (rimSides S₂ arcs₂ cs₂) := (hperm₂.map _).flatten
  -- the circles and the colours
  have hside : circ₁.map (·.map j₁) = circ₂.map (·.map j₂) := by
    have key := congrArg (List.map fun f => ((walk M (base.1 f)).map M.flip).reverse) hdiscs
    simp only [List.map_map, Function.comp_def, ← h₁.side_eq, ← h₂.side_eq, M.flip_flip] at key
    simpa only [circ₁, circ₂, List.map_map, Function.comp_def, List.map_reverse] using key.symm
  have hLmap : L₁.map (·.map j₁) = L₂.map (·.map j₂) := by
    simp only [L₁, L₂]
    rw [List.map_append (l₁ := circ₁), List.map_append (l₁ := circ₂), hpaths, hside]
  set r₁ := (L₁.map fun A => A.tail.reverse).flatten
  set r₂ := (L₂.map fun A => A.tail.reverse).flatten
  have hr : r₁.map j₁ = r₂.map j₂ := map_flatten_tail_reverse hLmap
  -- the orientation along all paths
  have hmem₂ : ∀ x ∈ (rimPaths S₂ arcs₂ cs₂).flatten,
      j₂ x ∈ CH.map j₂ ∨ ∃ y ∈ (rimPaths S₁ arcs₁ cs₁).flatten, j₂ x = j₁ y := fun x hx => by
    obtain ⟨A, hA, hxA⟩ := List.mem_flatten.1 hx
    rcases List.mem_cons.1 (hperm₂.mem_iff.2 hA) with rfl | hA'
    · exact Or.inl (List.mem_map_of_mem hxA)
    · have hA'' : A.map j₂ ∈ L₂.map (fun B => B.map j₂) := List.mem_map.2 ⟨A, hA', rfl⟩
      rw [← hLmap] at hA''
      obtain ⟨B, hB, e⟩ := List.mem_map.1 hA''
      obtain ⟨y, hy, e'⟩ := List.mem_map.1 (e.symm ▸ List.mem_map_of_mem hxA : j₂ x ∈ B.map j₁)
      exact Or.inr ⟨y, List.mem_flatten.2 ⟨B, hperm₁.mem_iff.1 (List.mem_cons_of_mem _ hB), hy⟩,
        e'.symm⟩
  obtain ⟨p, hp⟩ := exists_orientation_of_set o
      {z | z ∈ (rimPaths S₁ arcs₁ cs₁).flatten.map j₁ ∨ z ∈ CH.map j₂} (fun z hz hz' => by
    simp only [Set.mem_ofPred_eq, List.mem_map] at hz hz'
    rcases hz with ⟨y, hy, rfl⟩ | ⟨b, hb, rfl⟩ <;> rcases hz' with ⟨y', hy', e⟩ | ⟨b', hb', e⟩
    · obtain ⟨A, hA, hyA⟩ := List.mem_flatten.1 hy
      obtain ⟨A', hA', hyA'⟩ := List.mem_flatten.1 hy'
      rcases hrim₁.arc_or_circle hA with ⟨hAa, hAp⟩ | ⟨hc, -⟩
      · rw [hp₁ y (hAp y hyA).1] at e
        exact hrim₁.notMem_map_pair hA' (h₁.cutRim.injective e ▸ hyA')
          (List.mem_map_of_mem (List.mem_flatten.2 ⟨A, hAa, hyA⟩))
      · exact h₁.side_ne_flip hp₁' (hc y hyA) e
    · exact hCH b' hb' (by rw [e]; exact (h₁.edge_mem y).2)
    · exact hCH b hb (by rw [← M.edge_flip_eq, ← e]; exact (h₁.edge_mem y').1)
    · rcases hrim₂.arc_or_circle hCH' with ⟨-, hAp⟩ | ⟨hc, -⟩
      · rw [hp₂ b (hAp b hb).1] at e
        exact hrim₂.notMem_map_pair hCH' (h₂.cutRim.injective e ▸ hb')
          (List.mem_map_of_mem (List.mem_flatten.2 ⟨CH, hCHa, hb⟩))
      · exact h₂.side_ne_flip hp₂' (hc b hb) e)
  have hsgn₁ : ∀ b, p.1 (M.flip (j₁ b)) = rimSign pair₁ arcs₁ b :=
    hrim₁.sign_eq_rimSign hp₁ fun x hx => hp _ (Or.inl (List.mem_map_of_mem hx))
  have hsgn₂ : ∀ b, p.1 (M.flip (j₂ b)) = rimSign pair₂ arcs₂ b :=
    hrim₂.sign_eq_rimSign hp₂ fun x hx => hp _ <| (hmem₂ x hx).elim Or.inr fun ⟨y, hy, e⟩ =>
      Or.inl (e ▸ List.mem_map_of_mem hy)
  -- the shapes
  obtain ⟨σ₁, τ₁, d₁, hSh₁, hd₁, hσ₁⟩ := hrim₁.exists_treePathShape_forall_perm
  obtain ⟨σ₂, τ₂, d₂, hSh₂, hd₂, hσ₂⟩ := hrim₂.exists_treePathShape_forall_perm
  have hS₁ := hSh₁ _ hperm₁
  have hS₂ := hSh₂ _ hperm₂
  rw [List.map_cons, List.flatten_cons] at hS₁ hS₂ hperl₁ hperl₂
  change IsTreePathShape { S₁ with sign := rimSign pair₁ arcs₁ } pair₁ (AQ.tail.reverse ++ r₁) b₁
    _ σ₁ τ₁ d₁ at hS₁
  change IsTreePathShape { S₂ with sign := rimSign pair₂ arcs₂ } pair₂ (CH.tail.reverse ++ r₂) b₂
    _ σ₂ τ₂ d₂ at hS₂
  change (AQ.tail.reverse ++ r₁).Perm _ at hperl₁
  change (CH.tail.reverse ++ r₂).Perm _ at hperl₂
  -- points, kept sides and ends
  obtain ⟨hkh₁, hkl₁⟩ := hrim₁.isKeptSide_ends hperl₁
  obtain ⟨hkh₂, hkl₂⟩ := hrim₂.isKeptSide_ends hperl₂
  have hpne₁ : ∀ b ∈ AQ, pair₁ b ≠ b := fun b hb =>
    ((hrim₁.arc_or_circle hAQ).resolve_right fun hc =>
      hrim₁.notMem_map_pair hAQ hb ((hc.1 b hb) ▸ List.mem_map_of_mem
        (List.mem_flatten.2 ⟨AQ, hAQa, hb⟩))).2 b hb |>.1
  have hpne₂ : ∀ b ∈ CH, pair₂ b ≠ b := fun b hb =>
    ((hrim₂.arc_or_circle hCH').resolve_right fun hc =>
      hrim₂.notMem_map_pair hCH' hb ((hc.1 b hb) ▸ List.mem_map_of_mem
        (List.mem_flatten.2 ⟨CH, hCHa, hb⟩))).2 b hb |>.1
  have hlastQ : M.flip (j₁ (AQ.getLast hQ)) = j₁ (pair₁ (AQ.getLast hQ)) :=
    hp₁ _ (hpne₁ _ (List.getLast_mem hQ))
  have hlastL : M.flip (j₂ (CH.getLast hL)) = j₂ (pair₂ (CH.getLast hL)) :=
    hp₂ _ (hpne₂ _ (List.getLast_mem hL))
  have hvkeep : ∀ {b}, IsKeptSide S₁ pair₁ (AQ.tail.reverse ++ r₁) b →
      ∀ v ∈ AQ.tail.reverse ++ r₁, M.vert (j₁ b) ≠ M.vert (j₁ v) := fun {b} hb v hv e => by
    obtain ⟨hn, hn', -⟩ := h₁.isNextIn_point hp₁ hp₁' hS₁ hv
    rcases hn.eq_or_eq hn' (h₁.edge_mem b).1 e with e' | e'
    exacts [(h₁.kept_ne hp₁ hp₁' hb hv).1 e', (h₁.kept_ne hp₁ hp₁' hb hv).2 e']
  have hhd₁ : (AQ.tail.reverse ++ [AQ.head hQ]).head (by simp) = AQ.getLast hQ := by
    simp only [IsSubdividedRim.tail_reverse_append_head hQ, List.head_reverse]
  have hhd₂ : (CH.tail.reverse ++ [CH.head hL]).head (by simp) = CH.getLast hL := by
    simp only [IsSubdividedRim.tail_reverse_append_head hL, List.head_reverse]
  have hhdP : (AP.tail.reverse ++ [AP.head hP]).head (by simp) = AP.getLast hP := by
    simp only [IsSubdividedRim.tail_reverse_append_head hP, List.head_reverse]
  have hvertL : M.vert (j₂ (CH.head hL)) = M.vert (j₁ (AP.head hP)) := hjP.vert_eq
  have hvertL' : M.vert (M.flip (j₂ (CH.getLast hL))) =
      M.vert (j₁ (pair₁ (AQ.getLast hQ))) := by rw [← hlastQ]; exact hjL.vert_eq.symm
  have hoffL : ∀ a' ∈ CH.tail.reverse, ¬OnSpine M Γ₁ (M.vert (j₂ a')) := fun a' ha' =>
    hoff a' (List.mem_reverse.1 ha')
  have hcap : ∀ v ∈ CH, ∀ x, x = j₂ v ∨ x = M.flip (j₂ v) → OnSpine M Γ₁ (M.vert x) →
      M.vert x = M.vert (j₁ (AP.head hP)) ∨ M.vert x = M.vert (j₁ (pair₁ (AQ.getLast hQ))) := by
    intro v hv x hx hon
    rcases hx with rfl | rfl
    · rw [← List.cons_head_tail hL] at hv
      rcases List.mem_cons.1 hv with rfl | hv
      exacts [Or.inl hvertL, absurd hon (hoff v hv)]
    · rw [← List.dropLast_append_getLast hL, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · obtain ⟨u', b', v', e, hb'⟩ := exists_eq_append_of_mem_dropLast hv
        have hn := (h₂.isNextIn_next b').vert_eq
        rw [hrim₂.next_eq (hrim₂.mem_segs.1 _ hCH') e] at hn
        exact absurd (hn ▸ hon) (hoff b' hb')
      · exact Or.inr hvertL'
  have hoffQ : ∀ a' ∈ AQ.tail.reverse, ¬OnSpine M Γ₂ (M.vert (j₁ a')) := by
    rintro a' ha' ⟨d, hdv, hdΓ⟩
    obtain ⟨hdΓ', hd₁', hd₂'⟩ := (hΓ₂ d).1 hdΓ
    have hmem' : a' ∈ AQ.tail.reverse ++ r₁ := List.mem_append_left _ ha'
    by_cases hd : M.edge d ∈ Γ₁
    · obtain ⟨hn, hn', -⟩ := h₁.isNextIn_point hp₁ hp₁' hS₁ hmem'
      rcases hn.eq_or_eq hn' hd hdv with rfl | rfl
      · exact hd₁' (List.mem_map_of_mem (List.mem_of_mem_tail (List.mem_reverse.1 ha')))
      · obtain ⟨u', b', v', e⟩ := exists_eq_append_of_mem_tail (List.mem_reverse.1 ha')
        refine hd₂' ?_
        rw [M.flip_flip, hrim₁.next_eq (hrim₁.mem_segs.1 _ hAQ) e]
        exact List.mem_map_of_mem (by rw [e]; simp)
    · rcases ((hΓ d).1 hdΓ').resolve_left hd with hm | hm <;>
        obtain ⟨v, hv, e⟩ := List.mem_map.1 hm
      · rcases hcap v hv d (Or.inl e.symm) ⟨j₁ a', hdv.symm, (h₁.edge_mem a').1⟩ with e' | e'
        · exact hvkeep (hkh₁ AP hAP hP) a' hmem' (e'.symm.trans hdv)
        · exact hvkeep (hkl₁ AQ hAQa hQ) a' hmem' (e'.symm.trans hdv)
      · rcases hcap v hv d (Or.inr (by rw [e, M.flip_flip])) ⟨j₁ a', hdv.symm,
          (h₁.edge_mem a').1⟩ with e' | e'
        · exact hvkeep (hkh₁ AP hAP hP) a' hmem' (e'.symm.trans hdv)
        · exact hvkeep (hkl₁ AQ hAQa hQ) a' hmem' (e'.symm.trans hdv)
  have hbmem : ∀ {R : Type t} {f : R → D} {A : List R} {x : D},
      (∃ b ∈ A, x = f b ∨ x = M.flip (f b)) ↔ x ∈ A.map f ∨ M.flip x ∈ A.map f :=
      fun {R f A x} => by
    simp only [List.mem_map]
    refine ⟨fun ⟨b, hb, e⟩ => e.imp (fun e => ⟨b, hb, e.symm⟩) fun e =>
      ⟨b, hb, by rw [e, M.flip_flip]⟩, ?_⟩
    rintro (⟨b, hb, e⟩ | ⟨b, hb, e⟩)
    exacts [⟨b, hb, Or.inl e.symm⟩, ⟨b, hb, Or.inr (by rw [e, M.flip_flip])⟩]
  have hQ₁ : ∀ b, M.edge (j₁ b) ∈ Γ₁ := fun b => (h₁.edge_mem b).1
  -- the turns of the slide
  obtain ⟨tw, Δ, hturn, hΓ₁', hΓ₂'⟩ := exists_isSlideTurns_of_rims (p := p) (Γ := Γ)
    (kQ := AQ.tail.reverse) (kP := AP.tail.reverse) (hQ := AQ.head hQ) (hP := AP.head hP)
    (kL := CH.tail.reverse) (hL := CH.head hL)
    h₁ hp₁ hp₁' hsgn₁ h₂ hp₂ hp₂' hsgn₂ hS₁ hS₂ hr
    (fun e => by
      refine ⟨fun he => ?_, fun he => he.elim (fun he => hsub₁ he) fun he => hsub₂ he⟩
      obtain ⟨d, rfl⟩ := M.edge_surjective e
      refine ((hΓ d).1 he).imp id fun hd => (hΓ₂ d).2 ⟨he, fun hq' => ?_, fun hq' => ?_⟩
      · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hq'
        rcases hd with hd | hd <;> obtain ⟨b, hb, e⟩ := List.mem_map.1 hd
        · exact hCH b hb (e ▸ hQ₁ y)
        · exact hCH b hb (by rw [e, M.edge_flip_eq]; exact hQ₁ y)
      · obtain ⟨y, -, e'⟩ := List.mem_map.1 hq'
        rcases hd with hd | hd <;> obtain ⟨b, hb, e⟩ := List.mem_map.1 hd
        · exact hCH b hb (by rw [e, ← M.edge_flip_eq, ← e']; exact hQ₁ y)
        · exact hCH b hb (by rw [e, ← e']; exact hQ₁ y))
    (fun z hz => by
      simp only [IsSubdividedRim.tail_reverse_append_head, List.mem_reverse, hbmem]
      refine ⟨fun hn => ((hΓ z).1 hz).resolve_left hn, fun hc hn => ?_⟩
      rcases hc with hc | hc <;> obtain ⟨b, hb, e⟩ := List.mem_map.1 hc
      · exact hCH b hb (e ▸ hn)
      · exact hCH b hb (by rw [e, M.edge_flip_eq]; exact hn))
    (fun z hz => by
      simp only [IsSubdividedRim.tail_reverse_append_head, List.mem_reverse, hbmem]
      refine ⟨fun hn => ?_, fun hc hn => hc.elim ((hΓ₂ z).1 hn).2.1 ((hΓ₂ z).1 hn).2.2⟩
      by_contra hc
      rw [not_or] at hc
      exact hn ((hΓ₂ z).2 ⟨hz, hc⟩))
    (by rw [IsSubdividedRim.tail_reverse_append_head]
        exact hrim₂.isChain_next (hrim₂.mem_segs.1 _ hCH'))
    (by rw [IsSubdividedRim.tail_reverse_append_head]
        exact hrim₁.isChain_next (hrim₁.mem_segs.1 _ hAQ))
    (by rw [IsSubdividedRim.tail_reverse_append_head]
        exact hrim₁.isChain_next (hrim₁.mem_segs.1 _ hAP))
    (fun v hv => List.mem_flatten.2 ⟨AP.tail.reverse, List.mem_map.2 ⟨AP, by simp [L₁], rfl⟩, hv⟩)
    ⟨hkh₁ AQ hAQ hQ, hkh₁ AP hAP hP⟩
    ⟨hkh₂ CH hCH' hL, by rw [hhd₂]; exact hkl₂ CH hCHa hL⟩
    (by rw [hhd₁]; exact hkl₁ AQ hAQa hQ)
    (by rw [hhd₂]; exact hpne₂ _ (List.getLast_mem hL))
    (by rw [hhd₁]; exact hpne₁ _ (List.getLast_mem hQ))
    hoffL hoffQ
    (fun z hz v hv => by
      simp only [hhd₂, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · rw [hvertL]
        exact hvkeep (hkh₁ AP hAP hP) v hv
      · rw [← hlastL, hvertL']
        exact hvkeep (hkl₁ AQ hAQa hQ) v hv)
    (fun z hz v hv => by
      obtain ⟨y, hy, rfl⟩ : ∃ y, IsKeptSide S₁ pair₁ (AQ.tail.reverse ++ r₁) y ∧ z = j₁ y := by
        simp only [hhd₁, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        exacts [⟨_, hkh₁ AQ hAQ hQ, rfl⟩, ⟨_, hkl₁ AQ hAQa hQ, rfl⟩]
      rcases List.mem_append.1 hv with hv | hv
      · exact fun e => hoffL v hv ⟨j₁ y, e, hQ₁ y⟩
      · obtain ⟨v', hv', e⟩ := List.mem_map.1 (hr ▸ List.mem_map_of_mem hv : j₂ v ∈ r₁.map j₁)
        rw [← e]
        exact hvkeep hy v' (List.mem_append_right _ hv'))
    (by rw [hhd₂, ← hlastL]; exact hvL)
    (by rw [hhd₁, ← hlastQ]; exact hvQ)
    (by rw [IsSubdividedRim.tail_reverse_append_head, List.nodup_reverse]
        exact hrim₂.nodup_seg (hrim₂.mem_segs.1 _ hCH'))
    (by
      rw [IsSubdividedRim.tail_reverse_append_head, IsSubdividedRim.tail_reverse_append_head,
        List.nodup_append, List.nodup_reverse, List.nodup_reverse]
      refine ⟨hrim₁.nodup_seg (hrim₁.mem_segs.1 _ hAP),
        hrim₁.nodup_seg (hrim₁.mem_segs.1 _ hAQ), fun u hu v hv e => ?_⟩
      have hn := hrim₁.nodup
      simp only [rimPaths, arcs₁, List.flatten_append, List.flatten_cons, List.nodup_append,
        List.mem_append] at hn
      exact hn.1.1.2.1.2.2 u (List.mem_reverse.1 hu) v (Or.inl (List.mem_reverse.1 hv)) e)
    (by
      rw [hhd₁]
      exact fun e => hrim₁.notMem_map_pair hAP (x := AP.head hP) (List.head_mem hP)
        (e ▸ List.mem_map_of_mem (List.mem_flatten.2 ⟨AQ, hAQa, List.getLast_mem hQ⟩)))
    hjP (by simp only [hhdP]; exact hjQ) (by simp only [hhd₂, hhd₁, ← hlastL, ← hlastQ]; exact hjL)
  -- the roots of the common stem
  have hroot : ∀ {R : Type t} {σ : R → R} {b : R} {Wq W : List (List R)} {A : List R} (hA : A ≠ [])
      {T T' : TreeShape}, Wq.length = T'.len 0 →
      List.iterate σ b (T.len 0) = (Wq ++ A :: W).map (fun A => A.headD b) →
      T'.last σ b = A.head hA := by
    intro R σ b Wq W A hA T T' hlen he
    refine ((T'.iterate_len σ 0 b).symm.trans (congrArg (σ^[·] b) hlen.symm)).trans ?_
    have hl : Wq.length < T.len 0 := by
      have := congrArg List.length he
      simp only [List.length_iterate, List.length_map, List.length_append, List.length_cons] at this
      omega
    have := List.getElem_of_eq he (i := Wq.length) (by simpa using hl)
    simp only [List.getElem_iterate, List.getElem_map, List.getElem_append_right, le_refl,
      Nat.sub_self, List.getElem_cons_zero] at this
    rw [this]
    cases A with
    | nil => exact absurd rfl hA
    | cons x t => rfl
  have hP₀ : q.last σ₁ b₁ = AP.head hP := hroot hP hWq (hsegs₁ ▸ hσ₁)
  have hL₀ : q.last σ₂ b₂ = CH.head hL := hroot hL hVq (hsegs₂ ▸ hσ₂)
  -- the values
  obtain ⟨f₁, f₂, e, hv₁, hv₂, heq⟩ := hturn.exists_bandTreeValues hdim r w hf
    (fun d hd => h₁.cutRim.face_mem d fun e => hd (hsub₁ e)) hconn hχ hjoin
    (fun f hf' v hv he => by
      obtain ⟨i, rfl⟩ := h₁.exists_disc f hf'
      have hmem : M.edge (base.1 (disc₁ i)) ∈ Γ₁ := by
        by_contra hn
        have := h₁.cutRim.face_mem _ hn
        rw [base.2] at this
        exact hf' this
      have hpt : ∀ a' ∈ AQ.tail.reverse ++ r₁,
          M.vert (base.1 (disc₁ i)) ≠ M.vert (j₁ a') := fun a' ha' e' => by
        obtain ⟨hn, hn', -⟩ := h₁.isNextIn_point hp₁ hp₁' hS₁ ha'
        rcases hn.eq_or_eq hn' hmem e' with e₂ | e₂
        · exact hf' (by rw [← base.2 (disc₁ i), e₂]; exact h₁.face_side a')
        · have hs := congrArg List.head? (h₁.side_eq i)
          cases hne : S₁.side i with
          | nil =>
            have hlen := congrArg List.length (h₁.side_eq i)
            simp only [hne, List.map_nil, List.length_nil] at hlen
            have := (mem_walk_iff M (base.1 (disc₁ i)) (base.1 (disc₁ i))).2 rfl
            rw [List.eq_nil_of_length_eq_zero hlen.symm] at this
            exact List.not_mem_nil this
          | cons x xs =>
            refine hS₁.head_ne i a' ha' ?_
            show (S₁.side i).head? = _
            rw [hne, List.head?_cons, Option.some.injEq]
            have e₃ : M.flip (j₁ x) = base.1 (disc₁ i) := by
              have hw := h₁.side_eq i
              rw [hne, List.map_cons] at hw
              have h0 := List.getElem_of_eq hw (i := 0) (by simp)
              simpa [walk] using h0
            exact h₁.cutRim.injective (M.flip.injective (e₃.trans e₂))
      rcases List.mem_append.1 hv with hv | hv
      · rcases List.mem_append.1 hv with hv | hv <;> obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hv
        exacts [hoffL a' ha' ⟨_, he, hmem⟩, hpt a' (List.mem_append_left _ ha') he]
      · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hv
        exact hpt a' (List.mem_append_right _ ha') he)
    hΓ₁' hΓ₂' h₁ hs₁ hrim₁.root_cycle (hloop _) hp₁ hp₁' hsgn₁ h₂ hs₂ hrim₂.root_cycle (hloop _)
    hp₂ hp₂' hsgn₂ hq hS₁ List.map_append (by rw [hP₀]) hS₂ (by rw [List.map_append, hr])
    (by rw [hL₀]) hx
  -- the rows
  have hrow : ((q.append (spike (spike a r₀) c)).leaves σ₁ b₁).map
        (fun b => treeColour (leftDualColours (fun i => some (S₁.colour i)) (d₁ b))) =
      ((q.append (spike a (spike r₀ c))).leaves σ₂ b₂).map
        (fun b => treeColour (leftDualColours (fun i => some (S₂.colour i)) (d₂ b))) := by
    have key : ∀ {κ : Type t} {R : Type t} {S : BandShape C R κ} {dd : κ → F} {d : R → κ}
        {l : List R}, (∀ i, Y (dd i) = some (S.colour i)) →
        l.map (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) =
          ((l.map d).map dd).map fun f => treeColour (leftDualColours Y f) := by
      intro κ R S dd d l hY
      simp only [List.map_map]
      refine List.map_congr_left fun b _ => ?_
      simp only [Function.comp_apply, leftDualColours, hY]
    rw [key h₁.colour_eq, key h₂.colour_eq, hd₁, hd₂, hdiscs]
  set c₁ := (circ₁.map fun A => A.tail.reverse).flatten
  set c₂ := (circ₂.map fun A => A.tail.reverse).flatten
  set s₁ := ((aq ++ AP :: R).map fun A => A.tail.reverse).flatten
  set s₂ := ((aq' ++ AP' :: (R₁' ++ R₂')).map fun A => A.tail.reverse).flatten
  have hs₁' : r₁ = c₁ ++ s₁ := by
    simp only [r₁, c₁, s₁, L₁]
    rw [List.map_append (l₁ := circ₁), List.flatten_append]
  have hs₂' : r₂ = c₂ ++ s₂ := by
    simp only [r₂, c₂, s₂, L₂]
    rw [List.map_append (l₁ := circ₂), List.flatten_append]
  have hb₁ : s₁ ≠ [] := fun e =>
    hlong (List.reverse_eq_nil_iff.1
      (List.flatten_eq_nil_iff.1 e _ (List.mem_map.2 ⟨AP, by simp, rfl⟩)))
  have hb₂ : s₂ ≠ [] := fun e => hb₁ (List.map_eq_nil_iff.1
    ((map_flatten_tail_reverse hpaths).trans (List.map_eq_nil_iff.2 e) :))
  have hsw₁ := hSh₁ (circ₁ ++ AQ :: (aq ++ AP :: R))
    ((List.perm_middle.trans (by rfl)).trans hperm₁)
  have hsw₂ := hSh₂ (circ₂ ++ CH :: (aq' ++ AP' :: (R₁' ++ R₂')))
    ((List.perm_middle.trans (by rfl)).trans hperm₂)
  rw [List.map_append (l₁ := circ₁), List.flatten_append] at hsw₁
  rw [List.map_append (l₁ := circ₂), List.flatten_append] at hsw₂
  rw [hs₁', ← List.append_assoc] at hS₁ hv₁
  rw [hs₂', ← List.append_assoc] at hS₂ hv₂
  have hmemc : ∀ {R : Type t} {κ : Type t} {S : BandShape C R κ} {cs : List κ} {v : R},
      v ∈ ((cs.map fun i => (S.side i).reverse).map fun A => A.tail.reverse).flatten →
      ∃ c ∈ cs, v ∈ (S.side c).reverse.tail := fun {R κ S cs v} hv => by
    obtain ⟨B, hB, hvB⟩ := List.mem_flatten.1 hv
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hB
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hA
    exact ⟨c, hc, List.mem_reverse.1 hvB⟩
  have hw₁ := hv₁.swap hS₁
    (fun v hv => by obtain ⟨c, hc, hv⟩ := hmemc hv; exact (hrim₁.pair_eq_of_mem_tail hc hv).1)
    (fun v hv => by obtain ⟨c, hc, hv⟩ := hmemc hv; exact (hrim₁.pair_eq_of_mem_tail hc hv).2)
    (fun v hv => hrim₁.pair_ne_of_mem_tail hAQa (List.mem_reverse.1 hv)) hb₁
  have hw₂ := hv₂.swap hS₂
    (fun v hv => by obtain ⟨c, hc, hv⟩ := hmemc hv; exact (hrim₂.pair_eq_of_mem_tail hc hv).1)
    (fun v hv => by obtain ⟨c, hc, hv⟩ := hmemc hv; exact (hrim₂.pair_eq_of_mem_tail hc hv).2)
    (fun v hv => hrim₂.pair_ne_of_mem_tail hCHa (List.mem_reverse.1 hv)) hb₂
  rw [List.append_assoc] at hw₁ hw₂
  refine ⟨_, σ₁, τ₁, d₁, _, _, σ₂, τ₂, d₂, _, rfl, rfl, rfl, rfl, hsw₁, hsw₂, hd₁, hd₂, f₁, f₂,
    hrow, hw₁, hw₂, ?_⟩
  rw [List.length_map, List.length_map, List.length_reverse, List.length_reverse] at heq
  rw [← Linear.smul_comp, heq, Linear.smul_comp, Category.assoc]
  exact congrArg (fun g => w ^ AQ.tail.length • (f₁ ≫ g))
    (congrArg Center.Hom.f (flatIso_slide hrow e))

end ShortProofs.TuraevViroExtended

end
