/-
The value of a band in a tree sphere, determined by the functionals of the band.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandNetCompare
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainTransfer

/-!
# The tree value of functionals of a band

A decomposition into one cell around a band is given, up to isomorphism, by the shape of the band
and the pairing of the sides of its rim.  A fixed coloured graph on it is given by the functionals
of the band, and erasing the listed vertices of valency two leaves a tree sphere, where it has a
value.  So this value depends on the functionals alone, and states of any decompositions with
bands of this shape are compared through it.  The vertices are erased for prescribed signs of the
sides, which run through them; those of the shape, given by an order of the points, need not.

## Main definitions

* `IsOneCellBand`: one cell around a band, the sides of the rim paired as prescribed.
* `IsBandTreeValue`: a morphism is the tree value of functionals.

## Main results

* `IsOneCellBand.exists_orientation`, `IsOneCellBand.reorient`: other signs of the sides.
* `IsOneCellBand.exists_relabel`: such decompositions are isomorphic.
* `IsBandTreeValue.unique`: **the tree value is unique.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (CellRelabel leftDualColours)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {Rm : Type t} [Finite Rm] {κ : Type*}

/-- One ordinary 2-cell around a band of the shape `S`: all edges are on the rim, `pair b` is the
other side of the edge of `b` in the cell, or `b` itself when a disc is across, the first side of
the cell is at `b₀`, and the decomposition cut along the band is a sphere. -/
structure IsOneCellBand (S : BandShape C Rm κ) (pair : Rm → Rm) (b₀ : Rm) {D V E F : Type t}
    [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C)) (Γ : Set E)
    (j : Rm → D) (disc : κ → F) : Prop where
  band : IsBandIn S M o base Y Γ j disc
  sphere : band.cutRim.IsCutSphere k C o base
  eq_of_none : ∀ f f', Y f = none → Y f' = none → f = f'
  cover : ∀ e, ∃ b, M.edge (j b) = e
  flip_pair : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b)
  flip_self : ∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none
  base_root : base.1 (M.face (j b₀)) = j b₀
  vert_ne : M.vert (j b₀) ≠ M.vert (M.flip (j b₀))
  root_cycle : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q'
  component_eq : ∀ x y, band.cutRim.cutMap.component x = band.cutRim.cutMap.component y
  eulerChar : ∀ x, band.cutRim.cutMap.componentEulerChar (band.cutRim.cutMap.component x) = 2

namespace IsOneCellBand

variable {k} {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {o : Orientation M} {o' : Orientation M'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)} {Γ : Set E} {Γ' : Set E'}
  {j : Rm → D} {j' : Rm → D'} {disc : κ → F} {disc' : κ → F'}

/-- The darts are the sides of the rim and the sides of the discs across them. -/
theorem bijective_darts (h : IsOneCellBand k S pair b₀ M o base Y Γ j disc) :
    Function.Bijective (Sum.elim j fun b : {b // pair b = b} => M.flip (j b.1)) := by
  have hne : ∀ (b : Rm) (c : {b // pair b = b}), j b ≠ M.flip (j c.1) := fun b c e =>
    h.flip_self c.1 c.2 (e ▸ h.band.cutRim.face_rim b)
  constructor
  · rintro (b | c) (b' | c') e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · exact congrArg Sum.inl (h.band.cutRim.injective e)
    · exact absurd e (hne b c')
    · exact absurd e.symm (hne b' c)
    · exact congrArg Sum.inr (Subtype.ext (h.band.cutRim.injective (M.flip.injective e)))
  · intro d
    obtain ⟨b, hb⟩ := h.cover (M.edge d)
    rcases (M.edge_eq_iff _ _).1 hb with e | e
    · exact ⟨Sum.inl b, e.symm⟩
    · have e' : d = M.flip (j b) := by rw [e]
      by_cases hp : pair b = b
      · exact ⟨Sum.inr ⟨b, hp⟩, e'.symm⟩
      · exact ⟨Sum.inl (pair b), (h.flip_pair b hp).symm.trans e'.symm⟩

/-- An orientation with prescribed signs of the sides, opposite at the two sides of an edge. -/
theorem exists_orientation (h : IsOneCellBand k S pair b₀ M o base Y Γ j disc) {sgn : Rm → Bool}
    (hsgn : ∀ b, pair b ≠ b → sgn (pair b) = !sgn b) :
    ∃ p : Orientation M, ∀ b, p.1 (M.flip (j b)) = sgn b := by
  let e := Equiv.ofBijective _ h.bijective_darts
  let q : D → Bool := fun x => Sum.elim (fun b => !sgn b) (fun c => sgn c.1) (e.symm x)
  have hl : ∀ b, q (j b) = !sgn b := fun b => by
    show Sum.elim _ _ (e.symm (e (Sum.inl b))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hr : ∀ b, q (M.flip (j b)) = sgn b := fun b => by
    by_cases hp : pair b = b
    · show Sum.elim _ _ (e.symm (e (Sum.inr ⟨b, hp⟩))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · rw [h.flip_pair b hp, hl, hsgn b hp, Bool.not_not]
  refine ⟨⟨q, fun x => ?_⟩, hr⟩
  obtain ⟨b | c, rfl⟩ := h.bijective_darts.2 x
  · show q (M.flip (j b)) = !q (j b)
    rw [hr, hl, Bool.not_not]
  · show q (M.flip (M.flip (j c.1))) = !q (M.flip (j c.1))
    rw [M.flip_flip, hr, hl]

/-- One cell around a band for another orientation is one around the band with its signs. -/
theorem reorient (h : IsOneCellBand k S pair b₀ M o base Y Γ j disc) {p : Orientation M}
    {sgn : Rm → Bool} (hp : ∀ b, p.1 (M.flip (j b)) = sgn b) :
    IsOneCellBand k { S with sign := sgn } pair b₀ M p base Y Γ j disc :=
  ⟨⟨h.band.cutRim, hp, h.band.disc_injective, h.band.colour_eq, h.band.exists_disc,
    h.band.side_eq⟩, h.band.cutRim.isCutSphere_reorient h.sphere, h.eq_of_none, h.cover,
    h.flip_pair, h.flip_self, h.base_root, h.vert_ne, h.root_cycle, h.component_eq, h.eulerChar⟩

/-- The step inside the cell follows the rim backwards. -/
theorem step_rim (h : IsOneCellBand k S pair b₀ M o base Y Γ j disc) (b : Rm) :
    (M.rot⁻¹ * M.flip) (j (S.next b)) = j b := by
  obtain ⟨n, hn, hmin⟩ := h.band.cutRim.next b
  obtain rfl : n = 0 := by
    by_contra hne
    refine hmin 0 (Nat.pos_of_ne_zero hne) ?_
    obtain ⟨c, hc⟩ := h.cover (M.edge (M.rot^[0 + 1] (j b)))
    exact hc ▸ h.band.cutRim.edge_rim c
  rw [Equiv.Perm.mul_apply, hn]
  simp

/-- **Decompositions into one cell around bands of one shape and one pairing are isomorphic.** -/
theorem exists_relabel (h : IsOneCellBand k S pair b₀ M o base Y Γ j disc)
    (h' : IsOneCellBand k S pair b₀ M' o' base' Y' Γ' j' disc') :
    ∃ R : CellRelabel M M', (∀ b, R.dart (j b) = j' b) ∧ (∀ i, R.face (disc i) = disc' i) ∧
      (∀ f, Y f = Y' (R.face f)) ∧ (∀ d, o.1 d = o'.1 (R.dart d)) ∧
        ∀ f, R.dart (base.1 f) = base'.1 (R.face f) := by
  let e₁ := Equiv.ofBijective _ h.bijective_darts
  let e₂ := Equiv.ofBijective _ h'.bijective_darts
  let e : D ≃ D' := e₁.symm.trans e₂
  have hej : ∀ b, e (j b) = j' b := fun b => by
    show e₂ (e₁.symm (e₁ (Sum.inl b))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hef : ∀ b, e (M.flip (j b)) = M'.flip (j' b) := fun b => by
    by_cases hp : pair b = b
    · show e₂ (e₁.symm (e₁ (Sum.inr ⟨b, hp⟩))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · rw [h.flip_pair b hp, h'.flip_pair b hp, hej]
  have hflip : ∀ d, e (M.flip d) = M'.flip (e d) := fun d => by
    obtain ⟨b | c, rfl⟩ := h.bijective_darts.2 d
    · exact (hef b).trans (congrArg M'.flip (hej b).symm)
    · show e (M.flip (M.flip (j c.1))) = M'.flip (e (M.flip (j c.1)))
      rw [M.flip_flip, hej, hef, M'.flip_flip]
  -- the walks of the discs correspond
  have hwalk : ∀ i, (walk M (base.1 (disc i))).map e = walk M' (base'.1 (disc' i)) := fun i => by
    rw [← h.band.side_eq, ← h'.band.side_eq, List.map_map]
    exact List.map_congr_left fun b _ => hef b
  have hit : ∀ i m, e ((M.rot⁻¹ * M.flip)^[m] (base.1 (disc i))) =
      (M'.rot⁻¹ * M'.flip)^[m] (base'.1 (disc' i)) := fun i m => by
    have hlen : Function.minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base'.1 (disc' i)) =
        Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 (disc i)) := by
      have := congrArg List.length (hwalk i)
      simpa [walk] using this.symm
    set n := Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 (disc i))
    have hn : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts _)
    have h₁ : ∀ q, q < n → e ((M.rot⁻¹ * M.flip)^[q] (base.1 (disc i))) =
        (M'.rot⁻¹ * M'.flip)^[q] (base'.1 (disc' i)) := fun q hq => by
      have := List.getElem_of_eq (hwalk i) (i := q)
        (by simp only [walk, List.length_map, List.length_iterate]; exact hq)
      simpa [walk] using this
    rw [← Function.iterate_mod_minimalPeriod_eq (f := ⇑(M.rot⁻¹ * M.flip)),
      ← Function.iterate_mod_minimalPeriod_eq (f := ⇑(M'.rot⁻¹ * M'.flip)), hlen]
    exact h₁ _ (Nat.mod_lt _ hn)
  have hstep : ∀ d, e ((M.rot⁻¹ * M.flip) d) = (M'.rot⁻¹ * M'.flip) (e d) := fun d => by
    by_cases hd : Y (M.face d) = none
    · obtain ⟨b, rfl⟩ := h.band.cutRim.mem_range.2 ⟨hd, by
        obtain ⟨c, hc⟩ := h.cover (M.edge d)
        exact hc ▸ h.band.cutRim.edge_rim c⟩
      obtain ⟨c, rfl⟩ := S.next.surjective b
      rw [h.step_rim, hej, hej, h'.step_rim]
    · obtain ⟨i, hi⟩ := h.band.exists_disc _ hd
      obtain ⟨m, hm⟩ := ((M.face_eq_iff (base.1 (disc i)) d).1
        (by rw [base.2, hi])).exists_nat_pow_eq
      rw [← Equiv.Perm.iterate_eq_pow] at hm
      rw [← hm, hit, ← Function.iterate_succ_apply' (f := ⇑(M.rot⁻¹ * M.flip)), hit,
        Function.iterate_succ_apply']
  have hrot : ∀ d, e (M.rot d) = M'.rot (e d) := fun d => by
    obtain ⟨c, rfl⟩ := (M.rot⁻¹ * M.flip).surjective d
    rw [hstep, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    simp [hflip]
  let R := CellRelabel.ofDart e hrot hflip
  have hdisc : ∀ i, R.face (disc i) = disc' i := fun i => by
    rw [← base.2 (disc i), R.map_face]
    exact (congrArg M'.face (hit i 0)).trans (base'.2 _)
  have hnone : ∀ f, Y f = none → Y' (R.face f) = none := fun f hf => by
    obtain ⟨b, hb⟩ := h.band.cutRim.mem_range.2
      ⟨show M.face (base.1 f) ∈ _ by rw [base.2]; exact hf, by
        obtain ⟨c, hc⟩ := h.cover (M.edge (base.1 f))
        exact hc ▸ h.band.cutRim.edge_rim c⟩
    rw [← base.2 f, R.map_face, ← hb]
    exact (congrArg (fun x => Y' (M'.face x)) (hej b)).trans (h'.band.cutRim.face_rim b)
  refine ⟨R, hej, hdisc, fun f => ?_, fun d => ?_, fun f => ?_⟩
  · by_cases hf : Y f = none
    · rw [hf, hnone f hf]
    · obtain ⟨i, rfl⟩ := h.band.exists_disc f hf
      rw [hdisc, h.band.colour_eq, h'.band.colour_eq]
  · show o.1 d = o'.1 (e d)
    obtain ⟨b | c, rfl⟩ := h.bijective_darts.2 d
    · show o.1 (j b) = o'.1 (e (j b))
      have h₁ := o.2 (j b)
      have h₂ := o'.2 (j' b)
      rw [h.band.sign_eq] at h₁
      rw [h'.band.sign_eq, h₁] at h₂
      rw [hej]
      simpa using h₂
    · show o.1 (M.flip (j c.1)) = o'.1 (e (M.flip (j c.1)))
      rw [hef, h.band.sign_eq, h'.band.sign_eq]
  · by_cases hf : Y f = none
    · obtain rfl := h.eq_of_none f _ hf (h.band.cutRim.face_rim b₀)
      rw [h.base_root, R.map_face]
      exact (hej b₀).trans ((h'.base_root).symm.trans
        (congrArg (fun x => base'.1 (M'.face x)) (hej b₀).symm))
    · obtain ⟨i, rfl⟩ := h.band.exists_disc f hf
      rw [hdisc]
      exact hit i 0

end IsOneCellBand

variable [IsAlgClosed k] [IsSpherical C] [IsFusion k C] [Fintype κ]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (w : k)

/-- `f` is the tree value of the functionals `Φ` of a band: it is the evaluation, on the tree
sphere that erasing the vertices at the sides `l` leaves, of a fixed coloured graph on one cell
around the band with these functionals, read for the signs `sgn` of the sides. -/
def IsBandTreeValue (S : BandShape C Rm κ) (pair : Rm → Rm) (b₀ : Rm) (sgn : Rm → Bool)
    (l : List Rm)
    (T : TreeShape)
    (Φ : (∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) →
      (∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k) → k)
    (B : Center C) (f : 𝟙_ C ⟶ B.1) : Prop :=
  ∃ (D V E F : Type t) (_ : Finite D) (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C)) (Γ : Set E)
    (j : Rm → D) (disc : κ → F) (h : IsOneCellBand k S pair b₀ M o base Y Γ j disc)
    (p : Orientation M) (_ : ∀ b, p.1 (M.flip (j b)) = sgn b)
    (x : fixedNets k M o base.1 (leftDualColours Y)),
    (∀ g θ, h.band.bandNet h.sphere g θ r w x.1 = Φ g θ) ∧
      ∃ (D' V' E' F' : Type t) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F')
        (o' : Orientation M') (base' : F' → D') (Z' : F' → Option (Center C)) (ι : D' → D)
        (L : extendedSpace k C M p base.1 (leftDualColours Y) →ₗ[k]
          extendedSpace k C M' o' base' Z') (f₀ : F') (hT : IsTreeSphere M' base' Z' f₀ T)
        (e : treeBlock M' base' Z' f₀ T = B),
        VertexChain k M p base.1 (leftDualColours Y) M' o' base' Z' ι (l.map j) L ∧
          f = evalTree k o' hT (L (extendedReorient k M o p base.1 (leftDualColours Y) x.1)) ≫
            eqToHom (congrArg (·.1) e)

variable {k r w}

/-- **The tree value of functionals is unique.** -/
theorem IsBandTreeValue.unique
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (hw : w ≠ 0)
    {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm} {sgn : Rm → Bool} {l : List Rm}
    {T : TreeShape}
    {Φ : (∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) →
      (∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k) → k}
    {B : Center C} {f f' : 𝟙_ C ⟶ B.1}
    (hf : IsBandTreeValue k r w S pair b₀ sgn l T Φ B f)
    (hf' : IsBandTreeValue k r w S pair b₀ sgn l T Φ B f') : f = f' := by
  obtain ⟨D, V, E, F, _, M, o, base, Y, Γ, j, disc, h, p, hp, x, hx, D₁, V₁, E₁, F₁, _, M₁, o₁, base₁,
    Z₁, ι, L, f₀, hT, e, P, rfl⟩ := hf
  obtain ⟨D', V', E', F', _, M', o', base', Y', Γ', j', disc', h', p', hp', x', hx', D₂, V₂, E₂, F₂, _, M₂,
    o₂, base₂, Z₂, ι', L', g₀, hT', e', P', rfl⟩ := hf'
  obtain ⟨R, hj, hdisc, hY, ho, hb⟩ := h.exists_relabel h'
  have hnet := IsBandIn.relabelNet_eq_of_bandNet_eq R hdim r hr hY ho hb hj h.band h'.band hdisc
    h.sphere h'.sphere h'.vert_ne (h'.band.cutRim.face_rim b₀)
    (fun f hf => h'.eq_of_none f _ hf (h'.band.cutRim.face_rim b₀)) h'.cover h'.root_cycle
    (.inr b₀) (fun d' => h'.component_eq d' _) (h'.eulerChar _) hw
    (fun g θ => (hx g θ).trans (hx' g θ).symm)
  have hop : ∀ d, p.1 d = p'.1 (R.dart d) := fun d => by
    obtain ⟨b | c, rfl⟩ := h.bijective_darts.2 d
    · show p.1 (j b) = p'.1 (R.dart (j b))
      have h₁ := p.2 (j b)
      have h₂ := p'.2 (j' b)
      rw [hp] at h₁
      rw [hp', h₁] at h₂
      rw [hj]
      simpa using h₂
    · show p.1 (M.flip (j c.1)) = p'.1 (R.dart (M.flip (j c.1)))
      rw [R.map_flip, hj, hp, hp']
  obtain ⟨R', hZ', ho', hb', hd, hL⟩ := P.exists_relabel P' R
    (fun f => congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C) from y).map
      fun Z => (ᘁZ : DrinfeldCenter C)) (hY f)) hop hb
    (by rw [List.map_map]; exact List.map_congr_left fun b _ => hj b)
  have hf₀ : R'.face f₀ = g₀ := by
    have hnone : ∀ f, Z₂ f = none → Y' (M'.face (ι' (base₂ f))) = none := fun f hf =>
      Option.map_eq_none_iff.1 ((P'.colour_eq k base'.2 f).trans hf)
    have h₁ := hnone g₀ hT'.ordinary
    have h₂ := hnone _ ((hZ' f₀).symm.trans hT.ordinary)
    rw [← hT'.face_base (R'.face f₀), ← hT'.face_base g₀, P'.face_eq_iff k]
    exact h'.eq_of_none _ _ h₂ h₁
  have hZ : ∀ f, leftDualColours Y f = leftDualColours Y' (R.face f) := fun f =>
    congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C) from y).map
      fun Z => (ᘁZ : DrinfeldCenter C)) (hY f)
  have hre := (relabelNet_extendedReorient R hZ ho hop hb x.1).trans (congrArg _ hnet)
  refine (congrArg (· ≫ eqToHom _) ((evalTree_relabelNet R' hZ' ho' hb' hT hT' hf₀ _).trans
    (congrArg (· ≫ eqToHom _) ((congrArg (evalTree k o₂ hT') ((hL _).trans (congrArg L' hre)))))))
    |>.trans ?_
  rw [Category.assoc, eqToHom_trans]

end ShortProofs.TuraevViroExtended
