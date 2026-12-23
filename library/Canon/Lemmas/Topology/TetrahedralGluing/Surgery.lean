/-
Singling out a tetrahedron of the surroundings.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.MoveEquivalence
import Canon.Lemmas.Topology.TetrahedralGluing.PatchUnion

/-!
# Surgery on surroundings

One of the tetrahedra of the surroundings may be singled out into the patch, which gives four new
ports; surroundings may also have two ports more than a gluing needs.

This file is a lemma library.
-/

open Equiv

namespace TetrahedralGluing

variable {σ τ α : Type} {B : Type}

/-- Two pairings with the same partners and maps are one pairing. -/
@[ext]
theorem Pairing.ext {X : Type} {lab : X → Fin 4} {C D : Pairing X lab}
    (h : ∀ x, C.partner x = D.partner x) (h' : ∀ x, C.map x = D.map x) : C = D := by
  cases C; cases D
  obtain rfl := funext h
  obtain rfl := funext h'
  rfl

/-- The gluing carried along a bijection of the tetrahedra and relabellings of their vertices. -/
def relabel {σ' : Type} (K : TetrahedralGluing σ) (e : σ ≃ σ') (π : σ → Perm (Fin 4)) :
    TetrahedralGluing σ' where
  partner f := (e (K.partner (e.symm f.1, (π (e.symm f.1))⁻¹ f.2)).1,
    π (K.partner (e.symm f.1, (π (e.symm f.1))⁻¹ f.2)).1
      (K.partner (e.symm f.1, (π (e.symm f.1))⁻¹ f.2)).2)
  vertexMap f := π (K.partner (e.symm f.1, (π (e.symm f.1))⁻¹ f.2)).1 *
    K.vertexMap (e.symm f.1, (π (e.symm f.1))⁻¹ f.2) * (π (e.symm f.1))⁻¹
  partner_partner f := by simp [K.partner_partner]
  partner_ne f hf := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hf
    refine K.partner_ne (e.symm f.1, (π (e.symm f.1))⁻¹ f.2) ?_
    generalize K.partner (e.symm f.1, (π (e.symm f.1))⁻¹ f.2) = g at h1 h2 ⊢
    obtain ⟨g1, g2⟩ := g
    simp only at h1 h2
    simp [← h1, ← h2]
  vertexMap_self f := by simp [K.vertexMap_self]
  vertexMap_partner f := by simp [K.partner_partner, K.vertexMap_partner, mul_assoc]

/-- Carrying a gluing along a bijection and relabellings gives an isomorphic gluing. -/
theorem isIso_relabel {σ' : Type} (K : TetrahedralGluing σ) (e : σ ≃ σ') (π : σ → Perm (Fin 4)) :
    K.IsIso (K.relabel e π) :=
  ⟨e, π, fun f => by simp [relabel]⟩

/-- A face or port seen among two ports more. -/
abbrev oldPort (x : τ × Fin 4 ⊕ B) : τ × Fin 4 ⊕ (B ⊕ Fin 2) :=
  x.map id Sum.inl

/-- An old face or port is one of the old ones or a new port. -/
theorem oldPort_cases (y : τ × Fin 4 ⊕ (B ⊕ Fin 2)) :
    (∃ x, y = oldPort x) ∨ y = .inr (.inr 0) ∨ y = .inr (.inr 1) := by
  rcases y with f | b | q
  · exact .inl ⟨.inl f, rfl⟩
  · exact .inl ⟨.inr b, rfl⟩
  · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    exacts [.inr (.inl rfl), .inr (.inr rfl)]

/-- The label of a face or port does not change with two ports more. -/
@[simp]
theorem portLabel_oldPort (x : τ × Fin 4 ⊕ B) : portLabel (oldPort x) = portLabel x := by
  rcases x with f | b <;> rfl

/-- Old faces and ports stay different. -/
theorem oldPort_injective : Function.Injective (oldPort (τ := τ) (B := B)) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩

/-- An old face or port is not a new port. -/
@[simp]
theorem oldPort_ne_new (x : τ × Fin 4 ⊕ B) (q : Fin 2) : oldPort x ≠ .inr (.inr q) := by
  rcases x with f | b <;> simp

/-- A new port is not an old face or port. -/
@[simp]
theorem new_ne_oldPort (x : τ × Fin 4 ⊕ B) (q : Fin 2) : .inr (.inr q) ≠ oldPort x :=
  (oldPort_ne_new x q).symm

section SingleOut

variable [DecidableEq σ] (t : σ) (π : Perm (Fin 4))

/-- The tetrahedron alone as a patch, each of its four faces at its port. -/
def Patch.tetrahedron : Patch (Fin 1) (Fin 4) where
  partner
    | .inl f => .inr f.2
    | .inr i => .inl (0, i)
  map
    | .inl f => swap f.2 3
    | .inr i => swap i 3
  partner_partner x := by
    rcases x with ⟨a, i⟩ | i
    · simp [Subsingleton.elim a 0]
    · rfl
  partner_ne x := by rcases x with f | i <;> simp
  map_self x := by rcases x with f | i <;> simp [portLabel]
  map_partner x := by rcases x with f | i <;> simp
  isLeft_port _ := rfl

/-- The bijection between the faces and ports before and after `t` is singled out. -/
def singleOutEquiv :
    {s // s ≠ t} × Fin 4 ⊕ (B ⊕ Fin 4) ≃ σ × Fin 4 ⊕ B where
  toFun
    | .inl f => .inl (f.1.1, f.2)
    | .inr (.inl b) => .inr b
    | .inr (.inr i) => .inl (t, π i)
  invFun
    | .inl f => if h : f.1 = t then .inr (.inr (π⁻¹ f.2)) else .inl (⟨f.1, h⟩, f.2)
    | .inr b => .inr (.inl b)
  left_inv x := by
    rcases x with ⟨⟨s, hs⟩, a⟩ | b | i <;> simp [*]
  right_inv x := by
    rcases x with ⟨s, a⟩ | b
    · by_cases h : s = t <;> simp [h]
    · rfl

/-- The frame at a face or port after `t` is singled out. -/
def singleOutFrame : {s // s ≠ t} × Fin 4 ⊕ (B ⊕ Fin 4) → Perm (Fin 4)
  | .inr (.inr i) => π * swap i 3
  | _ => 1

/-- The frame carries the new label to the old one. -/
theorem singleOutFrame_label (y : {s // s ≠ t} × Fin 4 ⊕ (B ⊕ Fin 4)) :
    singleOutFrame t π y (portLabel y) = portLabel (singleOutEquiv t π y) := by
  rcases y with f | b | i <;> simp [singleOutFrame, singleOutEquiv, portLabel]

/-- The surroundings with the tetrahedron `t` singled out: its faces become four ports. -/
def Pairing.singleOut (C : Context σ B) : Context {s // s ≠ t} (B ⊕ Fin 4) where
  partner y := (singleOutEquiv t π).symm (C.partner (singleOutEquiv t π y))
  map y := (singleOutFrame t π ((singleOutEquiv t π).symm (C.partner (singleOutEquiv t π y))))⁻¹ *
    C.map (singleOutEquiv t π y) * singleOutFrame t π y
  partner_partner y := by simp [C.partner_partner]
  partner_ne y hy := C.partner_ne (singleOutEquiv t π y) ((Equiv.symm_apply_eq _).1 hy)
  map_self y := by
    rw [Perm.mul_apply, Perm.mul_apply, singleOutFrame_label, C.map_self, Perm.inv_eq_iff_eq,
      singleOutFrame_label, Equiv.apply_symm_apply]
  map_partner y := by simp [C.partner_partner, C.map_partner, mul_assoc]

/-- The bijection of the tetrahedra when `t` joins the patch. -/
def singleOutTetrahedra : σ ⊕ α ≃ {s // s ≠ t} ⊕ (α ⊕ Fin 1) where
  toFun
    | .inl s => if h : s = t then .inr (.inr 0) else .inl ⟨s, h⟩
    | .inr i => .inr (.inl i)
  invFun
    | .inl s => .inl s.1
    | .inr (.inl i) => .inr i
    | .inr (.inr _) => .inl t
  left_inv x := by
    rcases x with s | i
    · by_cases h : s = t <;> simp [h]
    · rfl
  right_inv x := by
    rcases x with ⟨s, hs⟩ | i | j
    · simp [hs]
    · rfl
    · simp [Subsingleton.elim j 0]

/-- Singling out a tetrahedron relabels the gluing. -/
theorem Patch.relabel_assemble_singleOut (P : Patch α B) (C : Context σ B) :
    (P.assemble C).relabel (singleOutTetrahedra t)
        (Sum.elim (fun s => if s = t then π⁻¹ else 1) fun _ => 1) =
      (P.union Patch.tetrahedron).assemble (C.singleOut t π) := by
  let r : σ ⊕ α → Perm (Fin 4) := Sum.elim (fun s => if s = t then π⁻¹ else 1) fun _ => 1
  let e : σ ⊕ α ≃ {s // s ≠ t} ⊕ (α ⊕ Fin 1) := singleOutTetrahedra t
  change (P.assemble C).relabel e r = _
  let φ := singleOutEquiv (B := B) t π
  have hold : ∀ y, ((P.union Patch.tetrahedron).embed y).1 =
        (e (P.embed (φ y)).1.1, r (P.embed (φ y)).1.1 (P.embed (φ y)).1.2) ∧
      ((P.union Patch.tetrahedron).embed y).2 =
        r (P.embed (φ y)).1.1 * (P.embed (φ y)).2 * singleOutFrame t π y := by
    rintro (⟨⟨s, hs⟩, a⟩ | b | i)
    · simp [embed, φ, singleOutEquiv, singleOutFrame, e, r, singleOutTetrahedra, hs]
    · have hf : (P.union Patch.tetrahedron).portFace (.inl b) =
          (.inl (P.portFace b).1, (P.portFace b).2) :=
        Sum.inl_injective ((P.union Patch.tetrahedron).inl_portFace _)
      simp only [embed, hf]
      simp [φ, singleOutEquiv, singleOutFrame, e, r, singleOutTetrahedra, union]
    · have hf : (P.union Patch.tetrahedron).portFace (.inr i) = (.inr 0, i) :=
        Sum.inl_injective ((P.union Patch.tetrahedron).inl_portFace _)
      simp only [embed, hf]
      simp [φ, singleOutEquiv, singleOutFrame, e, r, singleOutTetrahedra, union,
        Patch.tetrahedron]
  refine (P.union Patch.tetrahedron).eq_assemble _ _ (fun i g h => ?_) (fun y => ?_)
  · obtain ⟨i | i, a⟩ := i
    · cases hp : P.partner (.inl (i, a)) with
      | inr b => simp [union, hp] at h
      | inl k =>
        simp only [union, hp, Sum.map_inl, Sum.inl.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := P.assemble_inner C hp
        simp only at h1 h2
        simp [relabel, e, r, singleOutTetrahedra, union, h1, h2, Perm.one_def, Equiv.refl_symm,
          Perm.mul_def, Perm.inv_def]
    · simp [union, Patch.tetrahedron] at h
  · obtain ⟨k1, k2⟩ := P.assemble_embed C (φ y)
    obtain ⟨e1, e2⟩ := hold y
    obtain ⟨d1, d2⟩ := hold ((C.singleOut t π).partner y)
    have hφ : φ ((C.singleOut t π).partner y) = C.partner (φ y) := Equiv.apply_symm_apply _ _
    rw [hφ] at d1 d2
    rw [d1, d2, e1, e2]
    simp only [relabel, Equiv.symm_apply_apply, Perm.inv_eq_iff_eq.2 rfl, k1, k2]
    refine ⟨trivial, ?_⟩
    simp [Pairing.singleOut, φ, mul_assoc]

/-- Singling out a tetrahedron gives an isomorphic gluing. -/
theorem Patch.assemble_singleOut (P : Patch α B) (C : Context σ B) :
    (P.assemble C).IsIso ((P.union Patch.tetrahedron).assemble (C.singleOut t π)) :=
  Patch.relabel_assemble_singleOut t π P C ▸ isIso_relabel _ _ _

end SingleOut

end TetrahedralGluing
