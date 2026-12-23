/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.CopyMap
import Canon.Lemmas.OblomkovRozansky.FrameMinors
import Canon.OblomkovRozansky.ClosureRestriction
import Canon.OblomkovRozansky.Convolution

/-!
# The chain spaces of a closed braid word

Before the middle copies of a nested convolution are pushed forward, its closure lives on the
space of a point `((X, Y, v), Y')` of the restricted space and one point of `G × 𝔫` for each
middle copy.  The group of `G`, fixed to the diagonal Borel subgroup, is the copy `0`; it moves each
middle frame on the left.  The ring of regular functions is finitely generated, and a cover of the
restricted space pulls back to one of each chain space.

## Main definitions

* `OblomkovRozansky.chainSpace n l`: the space with `l` middle copies.
* `OblomkovRozansky.chainBase n l`, `OblomkovRozansky.chainProjection n l`: forgetting all middle
  copies, and the last one.
* `OblomkovRozansky.chainCover φ l`: the cover pulled back.

## Main results

* `OblomkovRozansky.fg_chainRing`: the ring is finitely generated.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky

open FreeTriple (matrixPart)

variable {n l : ℕ}

/-- The diagonal copy as a frame, one other copy and the scaling. -/
def slotHom (n : ℕ) (c : Fin (l + 1)) :
    EquivGroup Unit n (l + 1) →* EquivGroup (GL (Fin n) ℂ) n 1 where
  toFun h := ((h.2.1 0 : GL (Fin n) ℂ), fun _ => h.2.1 c, h.2.2)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem copyZero_mem {a : GL (Fin n) ℂ → ℂ} (ha : a ∈ regularFunctions (Fin n) ℂ) :
    (fun h : EquivGroup Unit n (l + 1) => a (h.2.1 0 : GL (Fin n) ℂ)) ∈
      equivGroupRing unitFunctions n (l + 1) :=
  mem_equivGroupRing_comp_restrictHom (innerCopy 0)
    (comp_closureHom_mem (a := fun h : EquivGroup (GL (Fin n) ℂ) n 2 => a h.1)
      (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))))

theorem slotHom_mem (c : Fin (l + 1)) {a : EquivGroup (GL (Fin n) ℂ) n 1 → ℂ}
    (ha : a ∈ equivGroupRing (regularFunctions (Fin n) ℂ) n 1) :
    (fun h => a (slotHom n c h)) ∈ equivGroupRing unitFunctions n (l + 1) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨a, ha, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx
    · exact copyZero_mem ha
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(c, p.2), rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨(c, p.2), rfl⟩))
    · refine Algebra.subset_adjoin (Or.inr ?_)
      rcases hx with rfl | rfl | rfl | rfl <;> simp [slotHom]
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- A point of the restricted space and `l` points of `G × 𝔫`. -/
@[ext]
structure ChainPoint (n l : ℕ) where
  /-- The point of the restricted space. -/
  base : RestrictedPoint n
  /-- The middle copies. -/
  flag : Fin l → flagFibre n

instance : SMul (EquivGroup Unit n (l + 1)) (ChainPoint n l) where
  smul h z := ⟨restrictHom Unit n (innerCopy 0) h • z.base,
    fun k => slotHom n k.succ h • z.flag k⟩

theorem smul_base (h : EquivGroup Unit n (l + 1)) (z : ChainPoint n l) :
    (h • z).base = restrictHom Unit n (innerCopy 0) h • z.base :=
  rfl

theorem smul_flag (h : EquivGroup Unit n (l + 1)) (z : ChainPoint n l) (k : Fin l) :
    (h • z).flag k = slotHom n k.succ h • z.flag k :=
  rfl

instance : MulAction (EquivGroup Unit n (l + 1)) (ChainPoint n l) where
  one_smul z := ChainPoint.ext (by rw [smul_base, map_one, one_smul])
    (funext fun k => by rw [smul_flag, map_one, one_smul])
  mul_smul g h z := ChainPoint.ext (by simp only [smul_base, map_mul, mul_smul])
    (funext fun k => by simp only [smul_flag, map_mul, mul_smul])

/-- The regular functions: those of the restricted point and of each middle copy. -/
def chainRing (n l : ℕ) : Subalgebra ℂ (ChainPoint n l → ℂ) :=
  Algebra.adjoin ℂ ((fun a z => a z.base) '' (restrictedRing n : Set (RestrictedPoint n → ℂ)) ∪
    Set.range fun (p : Fin l × (configRing n 1).map (restrictFlag n)) z => p.2.1 (z.flag p.1))

theorem base_mem_chainRing {a : RestrictedPoint n → ℂ} (ha : a ∈ restrictedRing n) :
    (fun z : ChainPoint n l => a z.base) ∈ chainRing n l :=
  Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)

theorem flag_mem_chainRing (k : Fin l) {a : flagFibre n → ℂ}
    (ha : a ∈ (configRing n 1).map (restrictFlag n)) :
    (fun z : ChainPoint n l => a (z.flag k)) ∈ chainRing n l :=
  Algebra.subset_adjoin (Or.inr ⟨(k, ⟨a, ha⟩), rfl⟩)

/-- The action of one middle copy is regular. -/
theorem flag_smul_mem (c : Fin (l + 1)) {a : flagFibre n → ℂ}
    (ha : a ∈ (configRing n 1).map (restrictFlag n)) :
    (fun p : EquivGroup Unit n (l + 1) × flagFibre n => a (slotHom n c p.1 • p.2)) ∈
      prodRing (equivGroupRing unitFunctions n (l + 1))
        ((configRing n 1).map (restrictFlag n)) := by
  obtain ⟨b, hb, rfl⟩ := ha
  suffices ∀ f ∈ prodRing (equivGroupRing (regularFunctions (Fin n) ℂ) n 1) (configRing n 1),
      (fun p : EquivGroup Unit n (l + 1) × flagFibre n => f (slotHom n c p.1, p.2.1)) ∈
        prodRing (equivGroupRing unitFunctions n (l + 1))
          ((configRing n 1).map (restrictFlag n)) from this _ (configRing_smul hb)
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact fst_mem_prodRing (slotHom_mem c hr)
    · exact snd_mem_prodRing (b := restrictFlag n r) ⟨r, hr, rfl⟩
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

theorem chainRing_smul {a : ChainPoint n l → ℂ} (ha : a ∈ chainRing n l) :
    (fun p : EquivGroup Unit n (l + 1) × ChainPoint n l => a (p.1 • p.2)) ∈
      prodRing (equivGroupRing unitFunctions n (l + 1)) (chainRing n l) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨b, hb, rfl⟩ | ⟨⟨k, b, hb⟩, rfl⟩
    · suffices ∀ f ∈ prodRing (equivGroupRing unitFunctions n 1) (restrictedRing n),
          (fun p : EquivGroup Unit n (l + 1) × ChainPoint n l =>
            f (restrictHom Unit n (innerCopy 0) p.1, p.2.base)) ∈
            prodRing (equivGroupRing unitFunctions n (l + 1)) (chainRing n l) from
        this _ (restrictedRing_smul hb)
      intro f hf
      induction hf using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
        · exact fst_mem_prodRing (mem_equivGroupRing_comp_restrictHom (innerCopy 0) hr)
        · exact snd_mem_prodRing (base_mem_chainRing hr)
      | algebraMap r => exact Subalgebra.algebraMap_mem _ r
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
    · suffices ∀ f ∈ prodRing (equivGroupRing unitFunctions n (l + 1))
            ((configRing n 1).map (restrictFlag n)),
          (fun p : EquivGroup Unit n (l + 1) × ChainPoint n l => f (p.1, p.2.flag k)) ∈
            prodRing (equivGroupRing unitFunctions n (l + 1)) (chainRing n l) from
        this _ (flag_smul_mem k.succ hb)
      intro f hf
      induction hf using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
        · exact fst_mem_prodRing hr
        · exact snd_mem_prodRing (flag_mem_chainRing k hr)
      | algebraMap r => exact Subalgebra.algebraMap_mem _ r
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-! ### Finite generation -/

theorem fg_restrictedRing (n : ℕ) : (restrictedRing n).FG := by
  let s : Set (RestrictedPoint n → ℂ) :=
    Set.range (fun (q : Fin 2 × Fin n × Fin n) z => z.triple.pair q.1 q.2.1 q.2.2) ∪
      Set.range (fun (i : Fin n) z => z.triple.v i) ∪
      Set.range (fun (p : Fin n × Fin n) z => z.Y' p.1 p.2)
  refine Subalgebra.fg_def.2 ⟨s, Set.toFinite s, le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le ?_
    rintro _ ((⟨q, rfl⟩ | ⟨i, rfl⟩) | ⟨p, rfl⟩)
    · exact triple_mem_restrictedRing (FreeTriple.entry q.1 q.2.1 q.2.2).2
    · exact triple_mem_restrictedRing (FreeTriple.vecEntry i).2
    · exact Y'_mem_restrictedRing p.1 p.2
  · refine Algebra.adjoin_le ?_
    rintro _ (⟨a, ha, rfl⟩ | ⟨p, rfl⟩)
    · simp only [SetLike.mem_coe] at ha ⊢
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ⟨q, rfl⟩ | ⟨i, rfl⟩
        · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, rfl⟩))
        · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
      | algebraMap r => exact Subalgebra.algebraMap_mem _ r
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
    · exact Algebra.subset_adjoin (Or.inr ⟨p, rfl⟩)

theorem fg_configRing (n m : ℕ) : (configRing n m).FG :=
  Subalgebra.fg_def.2 ⟨_, Set.toFinite _, rfl⟩

/-- The ring of a chain space is finitely generated. -/
theorem fg_chainRing (n l : ℕ) : (chainRing n l).FG := by
  obtain ⟨s, hs, hs'⟩ := Subalgebra.fg_def.1 (fg_restrictedRing n)
  obtain ⟨t, ht, ht'⟩ := Subalgebra.fg_def.1 ((fg_configRing n 1).map (restrictFlag n))
  let u : Set (ChainPoint n l → ℂ) := (fun a z => a z.base) '' s ∪
    ⋃ k : Fin l, (fun a z => a (z.flag k)) '' t
  refine Subalgebra.fg_def.2
    ⟨u, (hs.image _).union (Set.finite_iUnion fun k => ht.image _), le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le ?_
    rintro _ (⟨a, ha, rfl⟩ | h)
    · exact base_mem_chainRing (hs' ▸ Algebra.subset_adjoin ha)
    · obtain ⟨k, a, ha, rfl⟩ := Set.mem_iUnion.1 h
      exact flag_mem_chainRing k (ht' ▸ Algebra.subset_adjoin ha)
  · refine Algebra.adjoin_le ?_
    rintro _ (⟨a, ha, rfl⟩ | ⟨⟨k, a, ha⟩, rfl⟩)
    · simp only [SetLike.mem_coe] at ha ⊢
      rw [← hs'] at ha
      induction ha using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)
      | algebraMap r => exact Subalgebra.algebraMap_mem _ r
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
    · simp only [SetLike.mem_coe]
      rw [← ht'] at ha
      induction ha using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2 ⟨k, x, hx, rfl⟩))
      | algebraMap r => exact Subalgebra.algebraMap_mem _ r
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- The chains are an affine variety. -/
theorem isCoordinateRing_chainRing (n l : ℕ) : IsCoordinateRing (chainRing n l) := by
  let φ : (RestrictedPoint n → ℂ) →ₐ[ℂ] (ChainPoint n l → ℂ) :=
    AlgHom.pi fun z => Pi.evalAlgHom ℂ (fun _ => ℂ) z.base
  let ψ (k : Fin l) : (flagFibre n → ℂ) →ₐ[ℂ] (ChainPoint n l → ℂ) :=
    AlgHom.pi fun z => Pi.evalAlgHom ℂ (fun _ => ℂ) (z.flag k)
  refine isCoordinateRing_adjoin (fg_chainRing n l) (fun z z' h => ChainPoint.ext
    (isCoordinateRing_restrictedRing.2.1 (AlgHom.ext fun a => h _ (Or.inl ⟨a, a.2, rfl⟩)))
    (funext fun k => isCoordinateRing_restrictFlag.2.1 (AlgHom.ext fun a =>
      h _ (Or.inr ⟨(k, a), rfl⟩)))) fun χ => ?_
  obtain ⟨b, hb⟩ := isCoordinateRing_restrictedRing.2.2 (χ.comp
    ((φ.comp (restrictedRing n).val).codRestrict (chainRing n l) fun a => base_mem_chainRing a.2))
  choose w hw using fun k => isCoordinateRing_restrictFlag.2.2 (χ.comp
    (((ψ k).comp ((configRing n 1).map (restrictFlag n)).val).codRestrict (chainRing n l)
      fun a => flag_mem_chainRing k a.2))
  refine ⟨⟨b, w⟩, ?_⟩
  rintro _ (⟨a, ha, rfl⟩ | ⟨⟨k, a⟩, rfl⟩)
  exacts [(DFunLike.congr_fun hb ⟨a, ha⟩).symm, (DFunLike.congr_fun (hw k) a).symm]

/-- The restricted space with `l` middle copies. -/
abbrev chainSpace (n l : ℕ) : BorelSpace Unit unitFunctions n (l + 1) where
  Point := ChainPoint n l
  ring := chainRing n l
  variety := isCoordinateRing_chainRing n l
  regular_inv := fun _ _ => Algebra.mem_top
  regular_smul := fun _ => chainRing_smul

/-! ### Forgetting middle copies -/

/-- Forgetting the middle copies. -/
def chainBase (n l : ℕ) : CopyMap (chainSpace n l) (restrictedSpace n) where
  toFun := ChainPoint.base
  copies _ := 0
  groupPart := MonoidHom.fst _ _
  groupPart_regular a _ := Algebra.subset_adjoin
    (Or.inl (Or.inl (Or.inl ⟨a, Algebra.mem_top, rfl⟩)))
  regular _ := base_mem_chainRing
  map_smul _ _ := rfl

/-- The restricted space as the chain space with no middle copy. -/
def chainEmpty (n : ℕ) : CopyMap (restrictedSpace n) (chainSpace n 0) where
  toFun z := ⟨z, Fin.elim0⟩
  copies := id
  groupPart := MonoidHom.fst _ _
  groupPart_regular a _ := Algebra.subset_adjoin
    (Or.inl (Or.inl (Or.inl ⟨a, Algebra.mem_top, rfl⟩)))
  regular a ha := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨b, hb, rfl⟩ | ⟨⟨k, -⟩, rfl⟩
      · exact hb
      · exact k.elim0
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  map_smul h z := ChainPoint.ext
    (congrArg (· • z) (Prod.ext rfl (Prod.ext
      (funext fun k => congrArg h.2.1 (Subsingleton.elim k _)) rfl) :
        h = restrictHom Unit n (innerCopy 0) (h.1, fun k => h.2.1 (id k), h.2.2)))
    (funext fun k => k.elim0)

/-- The last middle copy, as the fibre of the projection that forgets it. -/
def lastFlag (n l : ℕ) : BorelSpace Unit unitFunctions n (l + 2) where
  Point := flagFibre n
  action := MulAction.compHom (flagFibre n) (slotHom n (Fin.last (l + 1)))
  ring := (configRing n 1).map (restrictFlag n)
  variety := isCoordinateRing_restrictFlag
  regular_inv _ _ := Algebra.mem_top
  regular_smul _ := flag_smul_mem (Fin.last (l + 1))

/-- A chain with one more middle copy as a chain and its last copy. -/
def splitLast (n l : ℕ) : ChainPoint n (l + 1) ≃ ChainPoint n l × flagFibre n where
  toFun z := (⟨z.base, Fin.init z.flag⟩, z.flag (Fin.last l))
  invFun p := ⟨p.1.base, Fin.snoc p.1.flag p.2⟩
  left_inv z := ChainPoint.ext rfl (Fin.snoc_init_self z.flag)
  right_inv _ := Prod.ext (ChainPoint.ext rfl (Fin.init_snoc (α := fun _ => flagFibre n) _ _))
    (Fin.snoc_last (α := fun _ => flagFibre n) _ _)

theorem splitLast_symm_mem {a : ChainPoint n (l + 1) → ℂ} (ha : a ∈ chainRing n (l + 1)) :
    (fun p => a ((splitLast n l).symm p)) ∈
      prodRing (chainRing n l) ((configRing n 1).map (restrictFlag n)) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨b, hb, rfl⟩ | ⟨⟨k, b, hb⟩, rfl⟩
    · exact fst_mem_prodRing (base_mem_chainRing hb)
    · cases k using Fin.lastCases with
      | last =>
        simp only [splitLast, Equiv.coe_fn_symm_mk, Fin.snoc_last]
        exact snd_mem_prodRing hb
      | cast k =>
        simp only [splitLast, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc]
        exact fst_mem_prodRing (flag_mem_chainRing k hb)
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

theorem splitLast_mem {f : ChainPoint n l × flagFibre n → ℂ}
    (hf : f ∈ prodRing (chainRing n l) ((configRing n 1).map (restrictFlag n))) :
    (fun z => f (splitLast n l z)) ∈ chainRing n (l + 1) := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · induction ha using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨c, hc, rfl⟩ | ⟨⟨k, c, hc⟩, rfl⟩
        · exact base_mem_chainRing hc
        · exact flag_mem_chainRing k.castSucc hc
      | algebraMap r => exact Subalgebra.algebraMap_mem _ r
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
    · exact flag_mem_chainRing (Fin.last l) hb
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- The projection that forgets the last middle copy. -/
def chainProjection (n l : ℕ) : (chainSpace n (l + 1)).Projection (chainSpace n l) where
  copy := Fin.last (l + 1)
  fibre := lastFlag n l
  equiv := splitLast n l
  equiv_smul h z := by
    refine Prod.ext (ChainPoint.ext ?_ (funext fun k => ?_)) ?_
    · exact congrArg (· • z.base) (Prod.ext rfl (Prod.ext (funext fun j => congrArg h.2.1
        (by simp [innerCopy])) rfl) : restrictHom Unit n (innerCopy 0) h = _)
    · refine congrArg (· • z.flag k.castSucc) (Prod.ext ?_ (Prod.ext (funext fun j => ?_) rfl) :
        slotHom n k.castSucc.succ h =
          slotHom n k.succ (restrictHom Unit n (Fin.succAboveOrderEmb (Fin.last (l + 1))) h))
      · simp [slotHom]
      · simp [slotHom]
    · exact congrArg (fun c => slotHom n c h • z.flag (Fin.last l)) (Fin.succ_last l)
  ring_iff a := ⟨splitLast_symm_mem, fun h => by
    have h' := splitLast_mem h
    exact (funext fun w => congrArg a ((splitLast n l).symm_apply_apply w) :
      (fun w => a ((splitLast n l).symm (splitLast n l w))) = a) ▸ h'⟩

/-! ### Covers -/

/-- A cover of the restricted space pulled back to a chain space. -/
abbrev chainCover {ι : Type} (φ : (restrictedSpace n).CoverFamily ι) (l : ℕ) :
    (chainSpace n l).CoverFamily ι :=
  CoverFamily.pull (chainBase n l) φ

end OblomkovRozansky
