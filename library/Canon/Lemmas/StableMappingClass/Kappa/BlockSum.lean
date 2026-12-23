/-
Acting on two blocks of handles at once.
-/
import Canon.Lemmas.GroupTheory.SurfaceWordAutomorphisms
import Canon.Lemmas.Surface.FiniteOrderSimple.SeparatingSplit

/-!
# The boundary sum of two stabilisers of surface words

Two automorphisms fixing the surface words of genus `a` and `b` act on the first `a` and the last
`b` of `a + b` handles, and fix the surface word of genus `a + b`.

## Main definitions and results

* `StableMappingClass.Kappa.leftBlock`, `rightBlock`, `blockSum`.
* `StableMappingClass.Kappa.blockSum_leftBlock`, `blockSum_rightBlock`, `expo_leftBlock`.
-/

open Surface (surfaceRelator)
open Surface.Johnson (wordStabilizer expo)

noncomputable section

namespace StableMappingClass.Kappa

variable {a b : ℕ}

variable (a b) in
/-- The first block of handles. -/
def leftBlock : FreeGroup (Fin a ⊕ Fin a) →* FreeGroup (Fin (a + b) ⊕ Fin (a + b)) :=
  FreeGroup.map (Sum.map (Fin.castAdd b) (Fin.castAdd b))

variable (a b) in
/-- The last block of handles. -/
def rightBlock : FreeGroup (Fin b ⊕ Fin b) →* FreeGroup (Fin (a + b) ⊕ Fin (a + b)) :=
  FreeGroup.map (Sum.map (Fin.natAdd a) (Fin.natAdd a))

/-- The word splits in the two blocks. -/
theorem surfaceRelator_blocks :
    surfaceRelator (a + b) =
      leftBlock a b (surfaceRelator a) * rightBlock a b (surfaceRelator b) :=
  Surface.FiniteOrderSimple.surfaceRelator_add a b

/-- Two endomorphisms on the two blocks. -/
def blockEnd (φ : FreeGroup (Fin a ⊕ Fin a) →* FreeGroup (Fin a ⊕ Fin a))
    (χ : FreeGroup (Fin b ⊕ Fin b) →* FreeGroup (Fin b ⊕ Fin b)) :
    FreeGroup (Fin (a + b) ⊕ Fin (a + b)) →* FreeGroup (Fin (a + b) ⊕ Fin (a + b)) :=
  FreeGroup.lift (Sum.elim
    (Fin.append (fun i => leftBlock a b (φ (FreeGroup.of (Sum.inl i))))
      fun i => rightBlock a b (χ (FreeGroup.of (Sum.inl i))))
    (Fin.append (fun i => leftBlock a b (φ (FreeGroup.of (Sum.inr i))))
      fun i => rightBlock a b (χ (FreeGroup.of (Sum.inr i)))))

theorem blockEnd_leftBlock (φ : FreeGroup (Fin a ⊕ Fin a) →* FreeGroup (Fin a ⊕ Fin a))
    (χ : FreeGroup (Fin b ⊕ Fin b) →* FreeGroup (Fin b ⊕ Fin b)) (v : FreeGroup (Fin a ⊕ Fin a)) :
    blockEnd φ χ (leftBlock a b v) = leftBlock a b (φ v) :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((blockEnd φ χ).comp (leftBlock a b))
    ((leftBlock a b).comp φ) fun x => by rcases x with i | i <;> simp [blockEnd, leftBlock]) v

theorem blockEnd_rightBlock (φ : FreeGroup (Fin a ⊕ Fin a) →* FreeGroup (Fin a ⊕ Fin a))
    (χ : FreeGroup (Fin b ⊕ Fin b) →* FreeGroup (Fin b ⊕ Fin b)) (v : FreeGroup (Fin b ⊕ Fin b)) :
    blockEnd φ χ (rightBlock a b v) = rightBlock a b (χ v) :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((blockEnd φ χ).comp (rightBlock a b))
    ((rightBlock a b).comp χ) fun x => by rcases x with i | i <;> simp [blockEnd, rightBlock]) v

/-- Homomorphisms of the free group of `a + b` handles are given on the blocks. -/
theorem hom_ext_blocks {G : Type} [Group G]
    {f f' : FreeGroup (Fin (a + b) ⊕ Fin (a + b)) →* G}
    (hl : ∀ v, f (leftBlock a b v) = f' (leftBlock a b v))
    (hr : ∀ v, f (rightBlock a b v) = f' (rightBlock a b v)) : f = f' :=
  FreeGroup.ext_hom _ _ fun x => by
    rcases x with i | i <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [leftBlock] using hl (FreeGroup.of (Sum.inl i))
    · simpa [rightBlock] using hr (FreeGroup.of (Sum.inl i))
    · simpa [leftBlock] using hl (FreeGroup.of (Sum.inr i))
    · simpa [rightBlock] using hr (FreeGroup.of (Sum.inr i))

variable (a b) in
/-- Two automorphisms on the two blocks. -/
def blockAut : MulAut (FreeGroup (Fin a ⊕ Fin a)) × MulAut (FreeGroup (Fin b ⊕ Fin b)) →*
    MulAut (FreeGroup (Fin (a + b) ⊕ Fin (a + b))) :=
  MonoidHom.mk'
    (fun θ => (blockEnd θ.1.toMonoidHom θ.2.toMonoidHom).toMulEquiv
      (blockEnd θ.1⁻¹.toMonoidHom θ.2⁻¹.toMonoidHom)
      (hom_ext_blocks (fun v => by simp [blockEnd_leftBlock])
        fun v => by simp [blockEnd_rightBlock])
      (hom_ext_blocks (fun v => by simp [blockEnd_leftBlock])
        fun v => by simp [blockEnd_rightBlock]))
    fun θ η => MulEquiv.toMonoidHom_injective (hom_ext_blocks
      (fun v => by simp [blockEnd_leftBlock]) fun v => by simp [blockEnd_rightBlock])

variable (a b) in
/-- **The boundary sum.** -/
def blockSum : wordStabilizer a × wordStabilizer b →* wordStabilizer (a + b) :=
  ((blockAut a b).comp
    (MonoidHom.prodMap (wordStabilizer a).subtype (wordStabilizer b).subtype)).codRestrict _
    fun θ => by
      have h1 : (θ.1 : MulAut (FreeGroup (Fin a ⊕ Fin a))) (surfaceRelator a) = surfaceRelator a :=
        θ.1.2
      have h2 : (θ.2 : MulAut (FreeGroup (Fin b ⊕ Fin b))) (surfaceRelator b) = surfaceRelator b :=
        θ.2.2
      rw [MulAction.mem_stabilizer_iff, surfaceRelator_blocks]
      simp [blockAut, blockEnd_leftBlock, blockEnd_rightBlock, h1, h2]

/-- The boundary sum on the first block. -/
@[simp] theorem blockSum_leftBlock (θ : wordStabilizer a × wordStabilizer b)
    (v : FreeGroup (Fin a ⊕ Fin a)) :
    (blockSum a b θ : MulAut (FreeGroup (Fin (a + b) ⊕ Fin (a + b)))) (leftBlock a b v) =
      leftBlock a b ((θ.1 : MulAut (FreeGroup (Fin a ⊕ Fin a))) v) :=
  blockEnd_leftBlock _ _ v

/-- The boundary sum on the last block. -/
@[simp] theorem blockSum_rightBlock (θ : wordStabilizer a × wordStabilizer b)
    (v : FreeGroup (Fin b ⊕ Fin b)) :
    (blockSum a b θ : MulAut (FreeGroup (Fin (a + b) ⊕ Fin (a + b)))) (rightBlock a b v) =
      rightBlock a b ((θ.2 : MulAut (FreeGroup (Fin b ⊕ Fin b))) v) :=
  blockEnd_rightBlock _ _ v

/-- The exponents on the first block. -/
theorem expo_leftBlock (v : FreeGroup (Fin a ⊕ Fin a)) :
    expo (leftBlock a b v) =
      Finsupp.mapDomain (Sum.map (Fin.castAdd b) (Fin.castAdd b)) (expo v) := by
  induction v using FreeGroup.induction_on with
  | C1 => simp
  | of x => simp [leftBlock]
  | inv_of x ih =>
    rw [map_inv, Surface.Johnson.expo_inv, ih, Surface.Johnson.expo_inv]
    exact (map_neg (Finsupp.mapDomain.addMonoidHom (M := ℤ) (Sum.map _ _)) _).symm
  | mul x y hx hy => rw [map_mul, Surface.Johnson.expo_mul, hx, hy, Surface.Johnson.expo_mul,
      Finsupp.mapDomain_add]

/-- The exponents on the last block. -/
theorem expo_rightBlock (v : FreeGroup (Fin b ⊕ Fin b)) :
    expo (rightBlock a b v) =
      Finsupp.mapDomain (Sum.map (Fin.natAdd a) (Fin.natAdd a)) (expo v) := by
  induction v using FreeGroup.induction_on with
  | C1 => simp
  | of x => simp [rightBlock]
  | inv_of x ih =>
    rw [map_inv, Surface.Johnson.expo_inv, ih, Surface.Johnson.expo_inv]
    exact (map_neg (Finsupp.mapDomain.addMonoidHom (M := ℤ) (Sum.map _ _)) _).symm
  | mul x y hx hy => rw [map_mul, Surface.Johnson.expo_mul, hx, hy, Surface.Johnson.expo_mul,
      Finsupp.mapDomain_add]

end StableMappingClass.Kappa
