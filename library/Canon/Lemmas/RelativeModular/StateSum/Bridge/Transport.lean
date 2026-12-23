/-
States with isomorphic colours have one contraction.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJInvariance
import Canon.Lemmas.RelativeModular.StateSum.Algebra.EndIso
import Canon.Lemmas.RelativeModular.StateSum.Basic.FaceBases

/-!
# Change of the colours of a state by isomorphic ones

A state is changed on every edge to an isomorphic colour in the same direction or to one
isomorphic to the dual in the other direction. The vectors at the vertices of the graphs move
along the isomorphisms of the ends, dual bases to dual bases, and the symbols stay.

## Main definitions

* `TuraevViro.HTriangulation.StateChange`: the data of such a change.
* `TuraevViro.HTriangulation.StateChange.faceBases`: the moved dual bases.

## Main results

* `TuraevViro.HTriangulation.StateChange.sum_eq`: the contraction stays.
-/

open CategoryTheory MonoidalCategory StringDiagram
open scoped Manifold

universe w₁ w v u

noncomputable section

namespace CategoryTheory.PivotalCategoryB.TetrahedralLabelling

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {L L' : TetrahedralLabelling C}

attribute [local instance] leftDualPairing edgePairing

/-- A vector moved along morphisms of the three ends. -/
def mapVector (u : ∀ a b h, L.edgeObj a b h ⟶ L'.edgeObj a b h) (τ : alternatingGroup (Fin 4))
    (φ : L.multiplicitySpace τ) : L'.multiplicitySpace τ :=
  φ ≫ (u (τ.1 0) (τ.1 1) (τ.1.injective.ne (by decide)) ⊗ₘ
    (u (τ.1 0) (τ.1 3) (τ.1.injective.ne (by decide)) ⊗ₘ
      u (τ.1 0) (τ.1 2) (τ.1.injective.ne (by decide))))

/-- Moving commutes with the cyclic isomorphisms. -/
theorem mapVector_cyclicMap (u : ∀ a b h, L.edgeObj a b h ⟶ L'.edgeObj a b h)
    (τ : alternatingGroup (Fin 4)) (φ : L.multiplicitySpace τ) :
    mapVector u (τ * turn) (L.cyclicMap τ φ) = L'.cyclicMap τ (mapVector u τ φ) := by
  have ne : ∀ i j : Fin 4, i ≠ j → τ.1 i ≠ τ.1 j := fun i j hij => τ.1.injective.ne hij
  refine Eq.trans ?_ (L'.cyclicMap_eq τ _).symm
  refine Eq.trans ?_ (rotateFirst_naturality (L.edgeObj (τ.1 1) (τ.1 0) (ne 1 0 (by decide))) _
    (L.edgePairing_compatible _ _ _) (L'.edgePairing_compatible _ _ _)
    (u _ _ (ne 0 1 (by decide))) (u _ _ (ne 0 3 (by decide))) (u _ _ (ne 0 2 (by decide))) φ).symm
  rw [L.cyclicMap_eq]
  rfl

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k}

/-- Isomorphisms of the ends that respect the evaluations keep the modified 6j-symbol. -/
theorem modifiedSixJ_mapVector (hC : RelativeModular.IsAmbidextrousSpherical k 𝒞 X d)
    (hL : RelativeModular.IsGenericSimple k 𝒞 X (L.edgeEnd 2 0 (by decide)).1)
    (hL' : RelativeModular.IsGenericSimple k 𝒞 X (L'.edgeEnd 2 0 (by decide)).1)
    (u : ∀ a b h, L.edgeObj a b h ≅ L'.edgeObj a b h)
    (hu : ∀ a b (h : a ≠ b), ((u a b h).hom ⊗ₘ (u b a h.symm).hom) ≫
      ε_ (L'.edgeObj b a h.symm) (L'.edgeObj a b h) = ε_ (L.edgeObj b a h.symm) (L.edgeObj a b h))
    (x : ∀ τ, L.multiplicitySpace τ) :
    L'.modifiedSixJ k
        (RelativeModular.IsGenericSimple k 𝒞 X) d
        (fun τ => mapVector (fun a b h => (u a b h).hom) τ (x τ)) =
      L.modifiedSixJ k (RelativeModular.IsGenericSimple k 𝒞 X) d x := by
  rw [ModifiedTrace.modifiedSixJ_eq_tetraEnd L hL x, ModifiedTrace.modifiedSixJ_eq_tetraEnd L' hL']
  have hp := hC.isPairwiseAmbidextrous
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← (hp.signedEnd hL).2, ← (hp.signedEnd hL').2]
    exact hC.dim_eq_of_iso _ _ (hp.signedEnd hL').1 (hp.signedEnd hL).1 (u 2 0 (by decide)).symm
  exact (TensorCat.endScalar_eq_of_iso k (u 2 0 (vertex_ne rfl))
    (L.tetraEnd_naturality L' (fun a b h => (u a b h).hom) hu (x (frame 2)) (x (frame 1))
      (x (frame 0)) (x (frame 3)))).symm

end CategoryTheory.PivotalCategoryB.TetrahedralLabelling

namespace TuraevViro.HTriangulation

open PivotalCategoryB RelativeModular
open TetrahedralLabelling (turn mapVector)

variable {M : Type*} [TopologicalSpace M] {L : Set M} {H : HTriangulation M L}
  {C : Type u} [Category.{v} C]

variable [MonoidalCategory C] [RightRigidCategory C]

variable (H) in
/-- A change of the colours of a state: on every edge whether the direction is reversed, and an
isomorphism to the new colour from the old one, or from its dual if it is. -/
structure StateChange (c c' : H.tri.Edge → C) (ε ε' : H.EdgeDirection) where
  /-- Whether the direction of an edge is reversed. -/
  rev : H.tri.Edge → Bool
  /-- The isomorphism to the new colour. -/
  iso : ∀ e, (bif rev e then ((c e)ᘁ : C) else c e) ≅ c' e
  /-- The new directions. -/
  forward_eq : ∀ t a b (h : a ≠ b),
    ε'.forward t a b = xor (ε.forward t a b) (rev (H.edgeBetween t a b h))

variable [PivotalCategoryB C] {c c' : H.tri.Edge → C} {ε ε' : H.EdgeDirection}
  (S : H.StateChange c c' ε ε')

attribute [local instance] leftDualPairing TetrahedralLabelling.edgePairing flipPairing flipPairing'

/-- The isomorphism of the objects of an end of an edge. -/
def StateChange.endIso (e : H.tri.Edge) (b b' : Bool) (hb : b' = xor b (S.rev e)) :
    signedEnd id (c e, b) ≅ signedEnd id (c' e, b') :=
  directionIso (S.rev e) (S.iso e) b ≪≫
    eqToIso (congrArg (signedEnd id) (Prod.ext rfl hb : (c' e, b') = (c' e, xor b (S.rev e))).symm)

/-- The isomorphisms at equal ends agree. -/
theorem StateChange.eqToHom_comp_endIso {e e₂ : H.tri.Edge} (he : e = e₂) {b b' b₂ b₂' : Bool}
    (hb : b = b₂) (h : b' = xor b (S.rev e)) (h₂ : b₂' = xor b₂ (S.rev e₂))
    (p : signedEnd id (c e, b) = signedEnd id (c e₂, b₂))
    (q : signedEnd id (c' e, b') = signedEnd id (c' e₂, b₂')) :
    eqToHom p ≫ (S.endIso e₂ b₂ b₂' h₂).hom = (S.endIso e b b' h).hom ≫ eqToHom q := by
  subst he hb
  obtain rfl : b' = b₂' := h.trans h₂.symm
  simp

/-- The isomorphisms respect the evaluations. -/
theorem StateChange.endIso_comp_evaluation {e e₂ : H.tri.Edge} (he : e₂ = e) {b b' b₂ b₂' : Bool}
    (hb : b₂ = !b) (h : b' = xor b (S.rev e)) (h₂ : b₂' = xor b₂ (S.rev e₂))
    (p : (c e, b) = ((c e₂, b₂).1, !(c e₂, b₂).2))
    (q : (c' e, b') = ((c' e₂, b₂').1, !(c' e₂, b₂').2)) :
    ((S.endIso e b b' h).hom ⊗ₘ (S.endIso e₂ b₂ b₂' h₂).hom) ≫
        @ExactPairing.evaluation _ _ _ (signedEnd id (c' e₂, b₂')) (signedEnd id (c' e, b'))
          (endPairing q) =
      @ExactPairing.evaluation _ _ _ (signedEnd id (c e₂, b₂)) (signedEnd id (c e, b))
        (endPairing p) := by
  subst he
  exact directionIso_comp_evaluation _ _ b b₂ hb
    (Prod.ext rfl h : (c' e₂, b') = (c' e₂, xor b (S.rev e₂)))
    (Prod.ext rfl h₂ : (c' e₂, b₂') = (c' e₂, xor b₂ (S.rev e₂))) q

/-- The isomorphism of the ends of the graph of a tetrahedron. -/
def StateChange.graphIso (t : H.tri.Tet) (σ : Equiv.Perm (Fin 4)) (a b : Fin 4) (h : a ≠ b) :
    (H.labelling c ε t σ).edgeObj a b h ≅ (H.labelling c' ε' t σ).edgeObj a b h :=
  S.endIso _ _ _ (S.forward_eq t _ _
    (σ.injective.ne ((by decide : ∀ a b : Fin 4, a ≠ b →
      (oppositeEdge a b).1 ≠ (oppositeEdge a b).2) a b h)))

/-- The isomorphisms of the ends of the graph respect its evaluations. -/
theorem StateChange.graphIso_comp_evaluation (t : H.tri.Tet) (σ : Equiv.Perm (Fin 4))
    (a b : Fin 4) (h : a ≠ b) :
    ((S.graphIso t σ a b h).hom ⊗ₘ (S.graphIso t σ b a h.symm).hom) ≫
        ε_ ((H.labelling c' ε' t σ).edgeObj b a h.symm) ((H.labelling c' ε' t σ).edgeObj a b h) =
      ε_ ((H.labelling c ε t σ).edgeObj b a h.symm) ((H.labelling c ε t σ).edgeObj a b h) := by
  have hne := σ.injective.ne ((by decide : ∀ a b : Fin 4, a ≠ b →
    (oppositeEdge a b).1 ≠ (oppositeEdge a b).2) a b h)
  have hswap : oppositeEdge b a = ((oppositeEdge a b).2, (oppositeEdge a b).1) :=
    (by decide : ∀ a b : Fin 4,
      oppositeEdge b a = ((oppositeEdge a b).2, (oppositeEdge a b).1)) a b
  refine S.endIso_comp_evaluation ?_ ?_ _ _ _ _
  · simp only [hswap]
    exact (show H.edgeBetween t _ _ hne.symm = H.edgeBetween t _ _ hne from edgeBetween_comm ..)
  · simp only [hswap]
    exact ε.forward_swap t _ _ hne

variable {π : H.tri.Tet → Equiv.Perm (Fin 4)}

/-- Side vectors moved along a change of colours. -/
def StateChange.side {f : H.tri.Face} {s : Bool} (x : H.SideVectors c ε π f s) :
    H.SideVectors c' ε' π f s :=
  fun t τ h => mapVector (fun a b h => (S.graphIso t (π t) a b h).hom) τ (x t τ h)

/-- Side vectors moved back along a change of colours. -/
def StateChange.sideBack {f : H.tri.Face} {s : Bool} (x : H.SideVectors c' ε' π f s) :
    H.SideVectors c ε π f s :=
  fun t τ h => mapVector (fun a b h => (S.graphIso t (π t) a b h).inv) τ (x t τ h)

/-- Moved symmetrised vectors are symmetrised. -/
theorem StateChange.isSymmetrizedSide_side {f : H.tri.Face} {s : Bool}
    {x : H.SideVectors c ε π f s} (hx : H.IsSymmetrizedSide c ε π x) :
    H.IsSymmetrizedSide c' ε' π (S.side x) := fun t τ h =>
  (congrArg (mapVector _ (τ * turn)) (hx t τ h)).trans
    (TetrahedralLabelling.mapVector_cyclicMap _ _ _)

/-- Symmetrised vectors moved back are symmetrised. -/
theorem StateChange.isSymmetrizedSide_sideBack {f : H.tri.Face} {s : Bool}
    {x : H.SideVectors c' ε' π f s} (hx : H.IsSymmetrizedSide c' ε' π x) :
    H.IsSymmetrizedSide c ε π (S.sideBack x) := fun t τ h =>
  (congrArg (mapVector _ (τ * turn)) (hx t τ h)).trans
    (TetrahedralLabelling.mapVector_cyclicMap _ _ _)

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k}

/-- Dual bases at the faces moved along a change of colours. -/
def StateChange.faceBases (hC : IsAmbidextrousSpherical k 𝒞 X d)
    (hgen : ∀ e, IsGenericSimple k 𝒞 X (c e)) (hgen' : ∀ e, IsGenericSimple k 𝒞 X (c' e))
    (B : H.FaceBases k 𝒞 X d c ε π) : H.FaceBases k 𝒞 X d c' ε' π where
  dim := B.dim
  vec f s i := S.side (B.vec f s i)
  symmetrized f s i := S.isSymmetrizedSide_side (B.symmetrized f s i)
  span f s x hx := by
    obtain ⟨a, ha⟩ := B.span f s (S.sideBack x) (S.isSymmetrizedSide_sideBack hx)
    refine ⟨a, fun t τ h => ?_⟩
    have e₁ := congrArg (mapVector (fun a b h => (S.graphIso t (π t) a b h).hom) τ) (ha t τ h)
    simp only [StateChange.side, StateChange.sideBack, mapVector] at e₁ ⊢
    refine Eq.trans ?_ (e₁.trans ?_)
    swap
    · exact (Preadditive.sum_comp _ _ _).trans
        (Finset.sum_congr rfl fun i _ => Linear.smul_comp _ _ _ _ _ _)
    exact ((Category.comp_id _).symm.trans (congrArg (x t τ h ≫ ·)
      (tensorIso (S.graphIso t (π t) (τ.1 0) (τ.1 1) (τ.1.injective.ne (by decide)))
        (tensorIso (S.graphIso t (π t) (τ.1 0) (τ.1 3) (τ.1.injective.ne (by decide)))
          (S.graphIso t (π t) (τ.1 0) (τ.1 2)
            (τ.1.injective.ne (by decide))))).inv_hom_id.symm)).trans
      (Category.assoc _ _ _).symm
  dual f i j t τ h := by
    obtain ⟨t', ρ, hρ, h₁, h₂, he, hp⟩ := B.dual f i j t τ h
    obtain rfl : t = (H.tri.side (f, false)).1 := (congrArg Prod.fst h).symm
    obtain rfl : t' = (H.tri.side (f, true)).1 := (congrArg Prod.fst hρ).symm
    set t := (H.tri.side (f, false)).1
    set t' := (H.tri.side (f, true)).1
    have hρτ : ∀ a, π t' (ρ.1 a) = H.tri.perm f (π t (τ.1 (Equiv.swap 1 2 a))) := by
      have e : ρ.1 = (π t')⁻¹ * H.tri.perm f * π t * τ.1 * Equiv.swap 1 2 := by
        refine (by decide +kernel : ∀ σ ρ : Equiv.Perm (Fin 4), σ 0 = ρ 0 → σ 1 = ρ 1 →
          σ 2 = ρ 2 → σ = ρ) _ _ ?_ ?_ ?_ <;>
          refine (π t').injective ?_ <;> simp [Equiv.swap_apply_of_ne_of_ne, h₁, h₂]
        exact (congrArg Prod.snd hρ).symm.trans
          ((H.tri.perm_apex f).symm.trans (congrArg _ (congrArg Prod.snd h)))
      intro a
      simp [e]
    have hne : ∀ i, i ≠ 0 → π t (τ.1 i) ≠ (H.tri.side (f, false)).2 := fun i hi e =>
      hi (τ.1.injective ((π t).injective (e.trans (congrArg Prod.snd h))))
    have hne' : ∀ i j, i ≠ j → π t (τ.1 i) ≠ π t (τ.1 j) := fun i j hij =>
      (π t).injective.ne (τ.1.injective.ne hij)
    have hρne : ∀ i j, i ≠ j → π t' (ρ.1 i) ≠ π t' (ρ.1 j) := fun i j hij =>
      (π t').injective.ne (ρ.1.injective.ne hij)
    -- the ends on the far side, by their edges and directions
    have hedge : ∀ (ε : H.EdgeDirection) (p q : Fin 4) (hpq : p ≠ q) (p' q' : Fin 4)
        (hp' : p' ≠ q') (_ : π t' (ρ.1 p) = H.tri.perm f (π t (τ.1 p')))
        (_ : π t' (ρ.1 q) = H.tri.perm f (π t (τ.1 q'))) (_ : p' ≠ 0) (_ : q' ≠ 0),
        H.edgeBetween t' (π t' (ρ.1 p)) (π t' (ρ.1 q)) (hρne p q hpq) =
            H.edgeBetween t (π t (τ.1 q')) (π t (τ.1 p')) (hne' q' p' hp'.symm) ∧
          ε.forward t' (π t' (ρ.1 p)) (π t' (ρ.1 q)) =
            !ε.forward t (π t (τ.1 q')) (π t (τ.1 p')) := by
      intro ε p q hpq p' q' hp' ep eq hp0 hq0
      have e := endBetween_perm (C := H.tri.Edge) (fun e => e) ε f (hne p' hp0) (hne q' hq0)
        (hne' p' q' hp')
      simp only [endBetween, Prod.mk.injEq] at e
      simp only [ep, eq]
      exact ⟨e.1.trans (edgeBetween_comm ..),
        e.2.trans (ε.forward_swap t _ _ (hne' q' p' hp'.symm))⟩
    have s₁ : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
    have s₂ : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
    have s₃ : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
    have e₁ := fun ε => hedge ε 2 3 (by decide) 1 3 (by decide) ((hρτ 2).trans (by rw [s₂]))
      ((hρτ 3).trans (by rw [s₃])) (by decide) (by decide)
    have e₂ := fun ε => hedge ε 1 2 (by decide) 2 1 (by decide) ((hρτ 1).trans (by rw [s₁]))
      ((hρτ 2).trans (by rw [s₂])) (by decide) (by decide)
    have e₃ := fun ε => hedge ε 3 1 (by decide) 3 2 (by decide) ((hρτ 3).trans (by rw [s₃]))
      ((hρτ 1).trans (by rw [s₁])) (by decide) (by decide)
    obtain ⟨o₁, o₂, o₃⟩ := oppositeEdge_apply ρ
    obtain ⟨q₁, q₂, q₃⟩ := oppositeEdge_apply τ
    have hflip : ∀ (c : H.tri.Edge → C) (ε : H.EdgeDirection),
        (H.labelling c ε t' (π t')).ends ρ =
          [flipEnd ((H.labelling c ε t (π t)).edgeEnd (τ.1 0) (τ.1 2)
              (τ.1.injective.ne (by decide))),
            flipEnd ((H.labelling c ε t (π t)).edgeEnd (τ.1 0) (τ.1 3)
              (τ.1.injective.ne (by decide))),
            flipEnd ((H.labelling c ε t (π t)).edgeEnd (τ.1 0) (τ.1 1)
              (τ.1.injective.ne (by decide)))] := by
      intro c ε
      rw [labelling_ends, labelling_edgeEnd _ (τ.1.injective.ne (by decide)) q₁,
        labelling_edgeEnd _ (τ.1.injective.ne (by decide)) q₂,
        labelling_edgeEnd _ (τ.1.injective.ne (by decide)) q₃]
      simp only [endBetween, flipEnd, (e₁ ε).1, (e₁ ε).2, (e₂ ε).1, (e₂ ε).2, (e₃ ε).1, (e₃ ε).2]
    refine ⟨t', ρ, hρ, h₁, h₂, hflip c' ε', ?_⟩
    rw [← hp]
    have flipHom : ∀ (a b : Fin 4) (hab : a ≠ b),
        (!ε'.forward t a b) = xor (!ε.forward t a b) (S.rev (H.edgeBetween t a b hab)) :=
      fun a b hab => by rw [S.forward_eq t a b hab]; simp
    let v := fun a b (hab : a ≠ b) => (S.endIso (H.edgeBetween t a b hab) _ _ (flipHom a b hab)).hom
    have hopp : ∀ a b : Fin 4, a ≠ b → π t (oppositeEdge a b).1 ≠ π t (oppositeEdge a b).2 :=
      fun a b hab => (π t).injective.ne ((by decide : ∀ a b : Fin 4, a ≠ b →
        (oppositeEdge a b).1 ≠ (oppositeEdge a b).2) a b hab)
    have hn : ∀ i : Fin 4, i ≠ 0 → τ.1 0 ≠ τ.1 i := fun i hi => τ.1.injective.ne hi.symm
    let u := fun i (hi : i ≠ 0) => S.graphIso t (π t) (τ.1 0) (τ.1 i) (hn i hi)
    refine Eq.trans ?_ (hC.thetaPairing_naturality (hgen _) (hgen' _) (u 1 (by decide))
      (u 3 (by decide)).hom (u 2 (by decide)).hom
      (v _ _ (hopp _ _ (hn 1 (by decide)))) (v _ _ (hopp _ _ (hn 3 (by decide))))
      (v _ _ (hopp _ _ (hn 2 (by decide)))) ?_ ?_ ?_ (B.vec f false i t τ h) _)
    · refine congrArg _ ?_
      simp only [StateChange.side, mapVector, Category.assoc]
      refine (Category.assoc _ _ _).trans (congrArg (B.vec f true j t' ρ hρ ≫ ·) ?_)
      have key : ∀ {A₁ A₂ A₃ A₁' A₂' A₃' B₁ B₂ B₃ B₁' B₂' B₃' : C} (p₁ : A₁ = B₁) (p₂ : A₂ = B₂)
          (p₃ : A₃ = B₃) (q₁ : A₁' = B₁') (q₂ : A₂' = B₂') (q₃ : A₃' = B₃') (x₁ : A₁ ⟶ A₁')
          (x₂ : A₂ ⟶ A₂') (x₃ : A₃ ⟶ A₃') (y₁ : B₁ ⟶ B₁') (y₂ : B₂ ⟶ B₂') (y₃ : B₃ ⟶ B₃')
          (p : A₁ ⊗ (A₂ ⊗ A₃) = B₁ ⊗ (B₂ ⊗ B₃)) (q : A₁' ⊗ (A₂' ⊗ A₃') = B₁' ⊗ (B₂' ⊗ B₃')),
          eqToHom p₁ ≫ y₁ = x₁ ≫ eqToHom q₁ → eqToHom p₂ ≫ y₂ = x₂ ≫ eqToHom q₂ →
          eqToHom p₃ ≫ y₃ = x₃ ≫ eqToHom q₃ →
          (x₁ ⊗ₘ (x₂ ⊗ₘ x₃)) ≫ eqToHom q = eqToHom p ≫ (y₁ ⊗ₘ (y₂ ⊗ₘ y₃)) := by
        rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl x₁ x₂ x₃ y₁ y₂ y₃ p q h₁ h₂ h₃
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₁ h₂ h₃ ⊢
        subst h₁ h₂ h₃
        rfl
      have lc := hflip c ε
      have lc' := hflip c' ε'
      simp only [TetrahedralLabelling.ends, List.cons.injEq, and_true] at lc lc'
      refine key (congrArg (signedEnd id) lc.1) (congrArg (signedEnd id) lc.2.1)
        (congrArg (signedEnd id) lc.2.2) (congrArg (signedEnd id) lc'.1)
        (congrArg (signedEnd id) lc'.2.1) (congrArg (signedEnd id) lc'.2.2) _ _ _ _ _ _ _ _ ?_ ?_ ?_
      · exact S.eqToHom_comp_endIso (by simp only [o₁, q₂]; exact (e₁ ε).1)
          (by simp only [labelling, o₁, q₂]; exact (e₁ ε).2) _ _ _ _
      · exact S.eqToHom_comp_endIso (by simp only [o₃, q₃]; exact (e₂ ε).1)
          (by simp only [labelling, o₃, q₃]; exact (e₂ ε).2) _ _ _ _
      · exact S.eqToHom_comp_endIso (by simp only [o₂, q₁]; exact (e₃ ε).1)
          (by simp only [labelling, o₂, q₁]; exact (e₃ ε).2) _ _ _ _
    · exact S.endIso_comp_evaluation rfl (Bool.not_not _).symm _ _ _ _
    · exact S.endIso_comp_evaluation rfl rfl _ _ _ _
    · exact S.endIso_comp_evaluation rfl rfl _ _ _ _

/-- A change of colours keeps the contraction of a state. -/
theorem StateChange.sum_eq (hC : IsAmbidextrousSpherical k 𝒞 X d)
    (hgen : ∀ e, IsGenericSimple k 𝒞 X (c e)) (hgen' : ∀ e, IsGenericSimple k 𝒞 X (c' e))
    (B : H.FaceBases k 𝒞 X d c ε π) [DecidableEq H.tri.Face] :
    (∑ r : ∀ f, Fin ((S.faceBases hC hgen hgen' B).dim f), ∏ t,
        (H.labelling c' ε' t (π t)).modifiedSixJ k
            (RelativeModular.IsGenericSimple k 𝒞 X) d fun τ =>
          (S.faceBases hC hgen hgen' B).vec (H.tri.side.symm (t, π t (τ.1 0))).1
            (H.tri.side.symm (t, π t (τ.1 0))).2 (r _) t τ (H.tri.side.apply_symm_apply _)) =
      ∑ r : ∀ f, Fin (B.dim f), ∏ t, (H.labelling c ε t (π t)).modifiedSixJ k
          (RelativeModular.IsGenericSimple k 𝒞 X) d fun τ =>
        B.vec (H.tri.side.symm (t, π t (τ.1 0))).1 (H.tri.side.symm (t, π t (τ.1 0))).2 (r _) t τ
          (H.tri.side.apply_symm_apply _) :=
  Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun t _ =>
    TetrahedralLabelling.modifiedSixJ_mapVector hC (hgen _) (hgen' _) (S.graphIso t (π t))
      (S.graphIso_comp_evaluation t (π t)) _

end TuraevViro.HTriangulation

end
