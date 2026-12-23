/-
Gluing disoriented surfaces between tangles.
-/
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.Tangles

/-!
# Gluing surfaces between tangles

Surfaces between tangles are glued as disoriented surfaces are, the strips over each boundary point
being joined too.  The double of a glued surface is the glued double, so that gluing gives surfaces.

## Main definitions and results

* `FurtherTheory.TangleSurface.comp`: the glued surface.
* `FurtherTheory.TangleSurface.double_comp`: doubling respects gluing.
-/

noncomputable section

namespace FurtherTheory

open ClarkMorrisonWalker ClarkMorrisonWalker.DisorientedSurface Sum

variable {I O : Type} {S T U V : DisorientedTangle I O}

namespace TangleSurface

variable (f : TangleSurface S T) (g : TangleSurface T U)

/-- A seam of the lower surface and one of the upper surface end at one middle mark. -/
def SeamJoined (a b : f.Seam ⊕ g.Seam) : Prop :=
  ∃ m : T.Mark, a = inl (f.seamOf (inr m)) ∧ b = inr (g.seamOf (inl m))

/-- A region of the lower surface and one of the upper surface contain one middle circle, the two
sides of seams at one side of a middle mark, or the two strips over one boundary point. -/
def RegionJoined (a b : f.Region ⊕ g.Region) : Prop :=
  (∃ c : T.Circle, a = inl (f.regionOf (inr (inl c))) ∧ b = inr (g.regionOf (inl c))) ∨
    ∃ x : T.Mark × Bool ⊕ I ⊕ O,
      a = inl (f.regionOf (inr (inr (Sum.map (Prod.map (f.seamOf ∘ inr) id) id x)))) ∧
      b = inr (g.regionOf (inr (inr (Sum.map (Prod.map (g.seamOf ∘ inl) id) id x))))

/-- The glued region along a middle interval, named by its start. -/
def middleRegion (x : T.Source × Bool ⊕ I) : Quot (f.RegionJoined g) :=
  Quot.mk _ (inl (f.regionOf (inr (inr (T.startOn (f.seamOf ∘ inr) x)))))

/-- The seam of the glued surface at an outer mark. -/
def glueSeamOf : S.Mark ⊕ U.Mark → Quot (f.SeamJoined g) :=
  Sum.elim (fun m => Quot.mk _ (inl (f.seamOf (inl m)))) fun m => Quot.mk _ (inr (g.seamOf (inr m)))

/-- The glued region on the given side of a glued seam. -/
def sideRegion (i : Bool) : Quot (f.SeamJoined g) → Quot (f.RegionJoined g) :=
  Quot.lift
    (Sum.elim (fun z => Quot.mk _ (inl (f.regionOf (inr (inr (inl (z, i)))))))
      fun z => Quot.mk _ (inr (g.regionOf (inr (inr (inl (z, i)))))))
    (by rintro _ _ ⟨m, rfl, rfl⟩; exact Quot.sound (.inr ⟨inl (m, i), rfl, rfl⟩))

/-- The region of the glued surface at a piece of its boundary. -/
def glueRegionOf : TanglePiece S U (Quot (f.SeamJoined g)) → Quot (f.RegionJoined g)
  | inl c => Quot.mk _ (inl (f.regionOf (inl c)))
  | inr (inl c) => Quot.mk _ (inr (g.regionOf (inr (inl c))))
  | inr (inr (inl (z, i))) => f.sideRegion g i z
  | inr (inr (inr p)) => Quot.mk _ (inl (f.regionOf (inr (inr (inr p)))))

/-- The Euler characteristic of a glued region: that of its pieces less one for each middle
interval in it. -/
def glueEuler (C : Quot (f.RegionJoined g)) : ℤ :=
  fiberSum (Sum.elim f.euler g.euler) (Quot.mk _) C -
    fiberSum (fun _ => (1 : ℤ)) (f.middleRegion g) C

variable [Finite I] [Finite O]

/-- The seams of the glued doubles are two copies of each glued seam, and one over each boundary
point. -/
def doubleSeam : Quot (f.double.SeamJoined g.double) ≃ Quot (f.SeamJoined g) × Bool ⊕ I ⊕ O where
  toFun := Quot.lift (Sum.elim (Sum.map (Prod.map (fun z => Quot.mk _ (inl z)) id) id)
      (Sum.map (Prod.map (fun z => Quot.mk _ (inr z)) id) id)) (by
    rintro _ _ ⟨(⟨s, c⟩ | i) | (⟨t, c⟩ | o), rfl, rfl⟩
    · exact congrArg (fun z => inl (z, c)) (Quot.sound ⟨inl s, rfl, rfl⟩)
    · rfl
    · exact congrArg (fun z => inl (z, c)) (Quot.sound ⟨inr t, rfl, rfl⟩)
    · rfl)
  invFun := Sum.elim (fun x => Quot.lift (fun z => Quot.mk _
      (Sum.map (fun z => inl (z, x.2)) (fun z => inl (z, x.2)) z)) (by
    rintro _ _ ⟨s | t, rfl, rfl⟩
    · exact Quot.sound ⟨inl (inl (s, x.2)), rfl, rfl⟩
    · exact Quot.sound ⟨inr (inl (t, x.2)), rfl, rfl⟩) x.1) fun p => Quot.mk _ (inl (inr p))
  left_inv := by
    rintro ⟨(⟨z, c⟩ | p) | (⟨z, c⟩ | (i | o))⟩
    · rfl
    · rfl
    · rfl
    · exact Quot.sound ⟨inl (inr i), rfl, rfl⟩
    · exact Quot.sound ⟨inr (inr o), rfl, rfl⟩
  right_inv := by rintro (⟨⟨z | z⟩, c⟩ | p) <;> rfl

/-- The regions of the glued doubles are two copies of each glued region. -/
def doubleRegion : Quot (f.double.RegionJoined g.double) ≃ Quot (f.RegionJoined g) × Bool where
  toFun := Quot.lift (Sum.elim (Prod.map (fun r => Quot.mk _ (inl r)) id)
      (Prod.map (fun r => Quot.mk _ (inr r)) id)) (by
    rintro _ _ (⟨⟨k, c⟩, rfl, rfl⟩ | ⟨(⟨s, c⟩ | i) | (⟨t, c⟩ | o), b, rfl, rfl⟩)
    · exact congrArg (·, c) (Quot.sound (.inl ⟨k, rfl, rfl⟩))
    · exact congrArg (·, c) (Quot.sound (.inr ⟨inl (inl s, b), rfl, rfl⟩))
    · exact congrArg (·, b) (Quot.sound (.inr ⟨inr (inl i), rfl, rfl⟩))
    · exact congrArg (·, c) (Quot.sound (.inr ⟨inl (inr t, b), rfl, rfl⟩))
    · exact congrArg (·, b) (Quot.sound (.inr ⟨inr (inr o), rfl, rfl⟩)))
  invFun x := Quot.lift (fun r => Quot.mk _ (Sum.map (·, x.2) (·, x.2) r)) (by
    rintro _ _ (⟨k, rfl, rfl⟩ | ⟨⟨s | t, b⟩ | (i | o), rfl, rfl⟩)
    · exact Quot.sound (.inl ⟨(k, x.2), rfl, rfl⟩)
    · exact Quot.sound (.inr ⟨inl (inl (s, x.2)), b, rfl, rfl⟩)
    · exact Quot.sound (.inr ⟨inr (inl (t, x.2)), b, rfl, rfl⟩)
    · exact Quot.sound (.inr ⟨inl (inr i), x.2, rfl, rfl⟩)
    · exact Quot.sound (.inr ⟨inr (inr o), x.2, rfl, rfl⟩)) x.1
  left_inv := by rintro ⟨⟨r, c⟩ | ⟨r, c⟩⟩ <;> rfl
  right_inv := by rintro ⟨⟨r | r⟩, c⟩ <;> rfl

/-- The glued doubles consist of two copies of what is glued. -/
theorem isDouble_glue : IsDouble (f.glueSeamOf g) (f.glueRegionOf g) (f.double.comp g.double)
    (f.doubleSeam g) (f.doubleRegion g) where
  seam := by
    rintro (((⟨s, c⟩ | i) | (⟨t, c⟩ | o)) | ((⟨s, c⟩ | i) | (⟨t, c⟩ | o))) <;> rfl
  region := by
    rintro (⟨k, c⟩ | ⟨k, c⟩ | ⟨⟨(⟨z, c⟩ | q) | (⟨z, c⟩ | (i | o))⟩, b⟩)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact congrArg (·, b) (Quot.sound (.inr ⟨inr (inl i), rfl, rfl⟩)).symm
    · exact congrArg (·, b) (Quot.sound (.inr ⟨inr (inr o), rfl, rfl⟩)).symm

omit [Finite I] [Finite O] in
/-- The sum over a fibre of two copies of a function is the sum over the fibre of the function. -/
theorem fiberSum_copies {α β α' β' M : Type*} [AddCommMonoid M] [Finite α] {e : α → M} {φ : α → β}
    (a : α × Bool ≃ α') (b : β' ≃ β × Bool) {e' : α' → M} {φ' : α' → β'}
    (he : ∀ x, e' (a x) = e x.1) (hφ : ∀ x, b (φ' (a x)) = (φ x.1, x.2)) (y : β') :
    fiberSum e' φ' y = fiberSum e φ (b y).1 := by
  classical
  have := Fintype.ofFinite α
  rw [← b.symm_apply_apply y, ← DisorientedSurface.fiberSum_equiv a b.symm e' φ'
    (fun x => (φ x.1, x.2)) fun x => (b.eq_symm_apply).2 (hφ x), b.apply_symm_apply]
  obtain ⟨y, c⟩ := b y
  simp only [fiberSum, finsum_eq_sum_of_fintype, Function.comp_apply, he]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases c <;> simp

theorem glueEuler_double (C : Quot (f.double.RegionJoined g.double)) :
    f.double.glueEuler g.double C = f.glueEuler g (f.doubleRegion g C).1 := by
  refine congrArg₂ (· - ·) ?_ ?_
  · exact fiberSum_copies (Equiv.sumProdDistrib _ _ _) (f.doubleRegion g)
      (by rintro ⟨_ | _, _⟩ <;> rfl) (by rintro ⟨_ | _, _⟩ <;> rfl) C
  · refine fiberSum_copies (copySide T.Source I) (f.doubleRegion g) (fun _ => rfl) ?_ C
    rintro ⟨_ | _, _⟩ <;> rfl

/-- The glued surface: seams joined at the middle marks, regions along the middle circles, intervals
and strips, dots added. -/
def comp : TangleSurface S U where
  Seam := Quot (f.SeamJoined g)
  Region := Quot (f.RegionJoined g)
  seamOf := f.glueSeamOf g
  regionOf := f.glueRegionOf g
  regionOf_step := (f.isDouble_glue g).regionOf_step
  euler := f.glueEuler g
  dots := fiberSum (Sum.elim f.dots g.dots) (Quot.mk _)
  seam_ends := (f.isDouble_glue g).seam_ends
  exists_genus r := by
    obtain ⟨n, hn⟩ := (f.isDouble_glue g).exists_genus r
    refine ⟨n, Eq.trans ?_ hn⟩
    exact (congrArg (fun x => f.glueEuler g x.1)
      ((f.doubleRegion g).apply_symm_apply (r, true))).symm.trans (f.glueEuler_double g _).symm

/-- **Doubling respects gluing.** -/
theorem double_comp : (f.double.comp g.double).IsHomeomorphic (f.comp g).double :=
  ⟨f.doubleSeam g, f.doubleRegion g, (f.isDouble_glue g).seam, (f.isDouble_glue g).region,
    fun C => (f.glueEuler_double g C).symm, fun C =>
      (fiberSum_copies (Equiv.sumProdDistrib _ _ _) (f.doubleRegion g)
        (by rintro ⟨_ | _, _⟩ <;> rfl) (by rintro ⟨_ | _, _⟩ <;> rfl) C).symm⟩

/-! ### The laws of gluing -/

variable {f g}

/-- Gluing respects homeomorphism. -/
theorem IsHomeomorphic.comp {f' : TangleSurface S T} {g' : TangleSurface T U}
    (hf : f.IsHomeomorphic f') (hg : g.IsHomeomorphic g') :
    (f.comp g).IsHomeomorphic (f'.comp g') := by
  obtain ⟨a, A, ha, hA, hea, hda⟩ := hf
  obtain ⟨b, B, hb, hB, heb, hdb⟩ := hg
  have hsA : ∀ x, A (f.regionOf (inr (inr (Sum.map (Prod.map (f.seamOf ∘ inr) id) id x)))) =
      f'.regionOf (inr (inr (Sum.map (Prod.map (f'.seamOf ∘ inr) id) id x))) := by
    rintro (⟨m, i⟩ | p) <;> simp [hA, ha]
  have hsB : ∀ x, B (g.regionOf (inr (inr (Sum.map (Prod.map (g.seamOf ∘ inl) id) id x)))) =
      g'.regionOf (inr (inr (Sum.map (Prod.map (g'.seamOf ∘ inl) id) id x))) := by
    rintro (⟨m, i⟩ | p) <;> simp [hB, hb]
  let eZ : Quot (f.SeamJoined g) ≃ Quot (f'.SeamJoined g') :=
    Quot.congr (a.sumCongr b) fun x y => by
      constructor
      · rintro ⟨m, rfl, rfl⟩; exact ⟨m, by simp [ha], by simp [hb]⟩
      · rintro ⟨m, hx, hy⟩
        exact ⟨m, (a.sumCongr b).injective (hx.trans (by simp [ha])),
          (a.sumCongr b).injective (hy.trans (by simp [hb]))⟩
  let eR : Quot (f.RegionJoined g) ≃ Quot (f'.RegionJoined g') :=
    Quot.congr (A.sumCongr B) fun x y => by
      constructor
      · rintro (⟨c, rfl, rfl⟩ | ⟨m, rfl, rfl⟩)
        · exact .inl ⟨c, by simp [hA], by simp [hB]⟩
        · exact .inr ⟨m, by simp [← hsA], by simp [← hsB]⟩
      · rintro (⟨c, hx, hy⟩ | ⟨m, hx, hy⟩)
        · exact .inl ⟨c, (A.sumCongr B).injective (hx.trans (by simp [hA])),
            (A.sumCongr B).injective (hy.trans (by simp [hB]))⟩
        · exact .inr ⟨m, (A.sumCongr B).injective (hx.trans (by simp [← hsA])),
            (A.sumCongr B).injective (hy.trans (by simp [← hsB]))⟩
  refine ⟨eZ, eR, ?_, ?_, fun C => ?_, fun C => ?_⟩
  · rintro (m | m)
    · exact congrArg (fun z => Quot.mk _ (inl z)) (ha _)
    · exact congrArg (fun z => Quot.mk _ (inr z)) (hb _)
  · rintro (c | c | ⟨⟨z | z⟩, i⟩ | p)
    · exact congrArg (fun z => Quot.mk _ (inl z)) (hA _)
    · exact congrArg (fun z => Quot.mk _ (inr z)) (hB _)
    · exact congrArg (fun z => Quot.mk _ (inl z)) (hA _)
    · exact congrArg (fun z => Quot.mk _ (inr z)) (hB _)
    · exact congrArg (fun z => Quot.mk _ (inl z)) (hA _)
  · have h₁ := DisorientedSurface.fiberSum_equiv (A.sumCongr B) eR (Sum.elim f'.euler g'.euler)
      (Quot.mk _) (Quot.mk _) (fun x => rfl) C
    have h₂ := DisorientedSurface.fiberSum_equiv (Equiv.refl (T.Source × Bool ⊕ I)) eR
      (fun _ => (1 : ℤ)) (f'.middleRegion g') (f.middleRegion g)
      (fun x => congrArg (fun z => Quot.mk _ (inl z)) (by
        rcases x with x | x
        exacts [(hsA (inl (inl x.1, x.2))).symm, (hsA (inr (inl x))).symm])) C
    refine congrArg₂ (· - ·) (h₁.symm.trans ?_) h₂.symm
    exact congrArg (fiberSum · _ C) (funext fun x => by rcases x with x | x <;> simp [hea, heb])
  · refine (DisorientedSurface.fiberSum_equiv (A.sumCongr B) eR (Sum.elim f'.dots g'.dots)
      (Quot.mk _) (Quot.mk _) (fun x => rfl) C).symm.trans ?_
    exact congrArg (fiberSum · _ C) (funext fun x => by rcases x with x | x <;> simp [hda, hdb])

omit [Finite I] [Finite O] in
/-- The region at a side of a seam or strip is that at the start of the interval there. -/
theorem regionOf_stripOf (f : TangleSurface S T) (x : S.Mark × Bool ⊕ I ⊕ O) :
    f.regionOf (inr (inr (S.startOn (f.seamOf ∘ inl) (stripOf S x)))) =
      f.regionOf (inr (inr (Sum.map (Prod.map (f.seamOf ∘ inl) id) id x))) := by
  rcases x with ⟨s | t, b⟩ | i | o
  · rfl
  · exact f.regionOf_step _ _ (.inl ⟨_, rfl, by simp [stripOf, DisorientedTangle.endOn]⟩)
  · rfl
  · exact f.regionOf_step _ _ (.inl ⟨_, rfl, by simp [stripOf, DisorientedTangle.endOn]⟩)

/-- The product below a surface changes nothing. -/
theorem isHomeomorphic_product_comp (f : TangleSurface S T) :
    ((product S).comp f).IsHomeomorphic f := by
  let seamTo : Quot ((product S).SeamJoined f) → f.Seam :=
    Quot.lift (Sum.elim (fun m => f.seamOf (inl m)) id) (by rintro _ _ ⟨m, rfl, rfl⟩; rfl)
  let base : (product S).Region → f.Region :=
    Sum.elim (fun c => f.regionOf (inl c))
      fun x => f.regionOf (inr (inr (S.startOn (f.seamOf ∘ inl) x)))
  let regionTo : Quot ((product S).RegionJoined f) → f.Region :=
    Quot.lift (Sum.elim base id) (by
      rintro _ _ (⟨c, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
      · rfl
      · rw [← regionOf_stripOf]
        rcases x with ⟨m, b⟩ | p <;> rfl)
  have zl : ∀ z, Quot.mk ((product S).SeamJoined f) (inr (seamTo z)) = z := by
    rintro ⟨m | z⟩
    exacts [(Quot.sound ⟨m, rfl, rfl⟩).symm, rfl]
  have rl : ∀ r, Quot.mk ((product S).RegionJoined f) (inr (regionTo r)) = r := by
    rintro ⟨(c | x | i) | r⟩
    · exact (Quot.sound (.inl ⟨c, rfl, rfl⟩)).symm
    · exact (Quot.sound (.inr ⟨inl (inl x.1, x.2), rfl, rfl⟩)).symm
    · exact (Quot.sound (.inr ⟨inr (inl i), rfl, rfl⟩)).symm
    · rfl
  let eR : Quot ((product S).RegionJoined f) ≃ f.Region :=
    ⟨regionTo, fun r => Quot.mk _ (inr r), rl, fun _ => rfl⟩
  refine ⟨⟨seamTo, fun z => Quot.mk _ (inr z), zl, fun _ => rfl⟩, eR, ?_, ?_, fun C => ?_,
    fun C => ?_⟩
  · rintro (m | m) <;> rfl
  · rintro (c | c | ⟨⟨m | z⟩, b⟩ | p)
    · rfl
    · rfl
    · exact f.regionOf_stripOf (inl (m, b))
    · rfl
    · exact f.regionOf_stripOf (inr p)
  · obtain ⟨r, rfl⟩ : ∃ r, Quot.mk ((product S).RegionJoined f) (inr r) = C := ⟨_, rl C⟩
    have hm : (product S).middleRegion f = fun x => Quot.mk _ (inl (inr x)) :=
      funext fun x => by rcases x with x | x <;> rfl
    have h₁ : fiberSum f.euler (Quot.mk ((product S).RegionJoined f) ∘ inr) (Quot.mk _ (inr r)) =
        f.euler r := DisorientedSurface.fiberSum_equiv_self' f.euler eR.symm r
    have h₂ : fiberSum (product S).euler (Quot.mk ((product S).RegionJoined f) ∘ inl)
        (Quot.mk _ (inr r)) = fiberSum (fun _ => (1 : ℤ)) ((product S).middleRegion f)
          (Quot.mk _ (inr r)) := by
      rw [hm]
      refine (DisorientedSurface.fiberSum_elim _ _ _ _).trans ?_
      rw [DisorientedSurface.fiberSum_zero, zero_add]
      rfl
    show f.euler r = fiberSum _ _ _ - _
    rw [DisorientedSurface.fiberSum_elim, h₁, h₂, add_sub_cancel_left]
  · obtain ⟨r, rfl⟩ : ∃ r, Quot.mk ((product S).RegionJoined f) (inr r) = C := ⟨_, rl C⟩
    have h₁ : fiberSum f.dots (Quot.mk ((product S).RegionJoined f) ∘ inr) (Quot.mk _ (inr r)) =
        f.dots r := DisorientedSurface.fiberSum_equiv_self' f.dots eR.symm r
    show f.dots r = fiberSum _ _ _
    rw [DisorientedSurface.fiberSum_elim, h₁]
    exact ((congrArg (· + f.dots r) (DisorientedSurface.fiberSum_zero _ _)).trans
      (zero_add _)).symm

omit [Finite I] [Finite O] in
/-- The region at a side of a seam or strip is that at the start of the interval there. -/
theorem regionOf_stripOf' (f : TangleSurface S T) (x : T.Mark × Bool ⊕ I ⊕ O) :
    f.regionOf (inr (inr (T.startOn (f.seamOf ∘ inr) (stripOf T x)))) =
      f.regionOf (inr (inr (Sum.map (Prod.map (f.seamOf ∘ inr) id) id x))) := by
  rcases x with ⟨s | t, b⟩ | i | o
  · rfl
  · exact f.regionOf_step _ _ (.inr ⟨_, rfl, by simp [stripOf, DisorientedTangle.endOn]⟩)
  · rfl
  · exact f.regionOf_step _ _ (.inr ⟨_, rfl, by simp [stripOf, DisorientedTangle.endOn]⟩)

/-- The product above a surface changes nothing. -/
theorem isHomeomorphic_comp_product (f : TangleSurface S T) :
    (f.comp (product T)).IsHomeomorphic f := by
  let seamTo : Quot (f.SeamJoined (product T)) → f.Seam :=
    Quot.lift (Sum.elim id fun m => f.seamOf (inr m)) (by rintro _ _ ⟨m, rfl, rfl⟩; rfl)
  let base : (product T).Region → f.Region :=
    Sum.elim (fun c => f.regionOf (inr (inl c)))
      fun x => f.regionOf (inr (inr (T.startOn (f.seamOf ∘ inr) x)))
  let regionTo : Quot (f.RegionJoined (product T)) → f.Region :=
    Quot.lift (Sum.elim id base) (by
      rintro _ _ (⟨c, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
      · rfl
      · refine (regionOf_stripOf' f x).symm.trans ?_
        rcases x with ⟨m, b⟩ | p <;> rfl)
  have zl : ∀ z, Quot.mk (f.SeamJoined (product T)) (inl (seamTo z)) = z := by
    rintro ⟨z | m⟩
    exacts [rfl, Quot.sound ⟨m, rfl, rfl⟩]
  have rl : ∀ r, Quot.mk (f.RegionJoined (product T)) (inl (regionTo r)) = r := by
    rintro ⟨r | (c | x | i)⟩
    · rfl
    · exact Quot.sound (.inl ⟨c, rfl, rfl⟩)
    · exact Quot.sound (.inr ⟨inl (inl x.1, x.2), rfl, rfl⟩)
    · exact Quot.sound (.inr ⟨inr (inl i), rfl, rfl⟩)
  let eR : Quot (f.RegionJoined (product T)) ≃ f.Region :=
    ⟨regionTo, fun r => Quot.mk _ (inl r), rl, fun _ => rfl⟩
  refine ⟨⟨seamTo, fun z => Quot.mk _ (inl z), zl, fun _ => rfl⟩, eR, ?_, ?_, fun C => ?_,
    fun C => ?_⟩
  · rintro (m | m) <;> rfl
  · rintro (c | c | ⟨⟨z | m⟩, b⟩ | p)
    · rfl
    · rfl
    · rfl
    · exact f.regionOf_stripOf' (inl (m, b))
    · rfl
  · obtain ⟨r, rfl⟩ : ∃ r, Quot.mk (f.RegionJoined (product T)) (inl r) = C := ⟨_, rl C⟩
    have hm : f.middleRegion (product T) = fun x => Quot.mk _ (inr (inr x)) := funext fun x => by
      rcases x with x | i
      exacts [Quot.sound (.inr ⟨inl (inl x.1, x.2), rfl, rfl⟩),
        Quot.sound (.inr ⟨inr (inl i), rfl, rfl⟩)]
    have h₁ : fiberSum f.euler (Quot.mk (f.RegionJoined (product T)) ∘ inl) (Quot.mk _ (inl r)) =
        f.euler r := DisorientedSurface.fiberSum_equiv_self' f.euler eR.symm r
    have h₂ : fiberSum (product T).euler (Quot.mk (f.RegionJoined (product T)) ∘ inr)
        (Quot.mk _ (inl r)) = fiberSum (fun _ => (1 : ℤ)) (f.middleRegion (product T))
          (Quot.mk _ (inl r)) := by
      rw [hm]
      refine (DisorientedSurface.fiberSum_elim _ _ _ _).trans ?_
      rw [DisorientedSurface.fiberSum_zero, zero_add]
      rfl
    show f.euler r = fiberSum _ _ _ - _
    rw [DisorientedSurface.fiberSum_elim, h₁, h₂, add_sub_cancel_right]
  · obtain ⟨r, rfl⟩ : ∃ r, Quot.mk (f.RegionJoined (product T)) (inl r) = C := ⟨_, rl C⟩
    have h₁ : fiberSum f.dots (Quot.mk (f.RegionJoined (product T)) ∘ inl) (Quot.mk _ (inl r)) =
        f.dots r := DisorientedSurface.fiberSum_equiv_self' f.dots eR.symm r
    show f.dots r = fiberSum _ _ _
    rw [DisorientedSurface.fiberSum_elim, h₁]
    exact ((congrArg (f.dots r + ·) (DisorientedSurface.fiberSum_zero _ _)).trans
      (add_zero _)).symm

/-- Gluing is associative. -/
theorem isHomeomorphic_comp_assoc (f : TangleSurface S T) (g : TangleSurface T U)
    (h : TangleSurface U V) : ((f.comp g).comp h).IsHomeomorphic (f.comp (g.comp h)) := by
  let lowerPair : Quot (f.RegionJoined g) → Quot (f.RegionJoined (g.comp h)) :=
    Quot.lift (Sum.elim (fun r => Quot.mk _ (inl r)) fun r => Quot.mk _ (inr (Quot.mk _ (inl r))))
      (by
        rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, rfl, rfl⟩)
        · exact Quot.sound (.inl ⟨c, rfl, rfl⟩)
        · refine Quot.sound (.inr ⟨m, rfl, ?_⟩)
          rcases m with m | p <;> rfl)
  let upperPair : Quot (g.RegionJoined h) → Quot ((f.comp g).RegionJoined h) :=
    Quot.lift (Sum.elim (fun r => Quot.mk _ (inl (Quot.mk _ (inr r)))) fun r => Quot.mk _ (inr r))
      (by
        rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, rfl, rfl⟩)
        · exact Quot.sound (.inl ⟨c, rfl, rfl⟩)
        · refine Quot.sound (.inr ⟨m, ?_, rfl⟩)
          rcases m with m | p
          · rfl
          · exact congrArg inl (Quot.sound (.inr ⟨inr p, rfl, rfl⟩)).symm)
  let eR : Quot ((f.comp g).RegionJoined h) ≃ Quot (f.RegionJoined (g.comp h)) := {
    toFun := Quot.lift
      (Sum.elim lowerPair fun r => Quot.mk _ (inr (Quot.mk _ (inr r)))) (by
        rintro _ _ (⟨c, rfl, rfl⟩ | ⟨⟨m, i⟩ | p, rfl, rfl⟩)
        · exact congrArg (fun r => Quot.mk _ (inr r)) (Quot.sound (.inl ⟨c, rfl, rfl⟩))
        · exact congrArg (fun r => Quot.mk _ (inr r)) (Quot.sound (.inr ⟨inl (m, i), rfl, rfl⟩))
        · exact (Quot.sound (.inr ⟨inr p, rfl, rfl⟩)).trans
            (congrArg (fun r => Quot.mk _ (inr r)) (Quot.sound (.inr ⟨inr p, rfl, rfl⟩))))
    invFun := Quot.lift
      (Sum.elim (fun r => Quot.mk _ (inl (Quot.mk _ (inl r)))) upperPair) (by
        rintro _ _ (⟨c, rfl, rfl⟩ | ⟨⟨m, i⟩ | p, rfl, rfl⟩)
        · exact congrArg (fun r => Quot.mk _ (inl r)) (Quot.sound (.inl ⟨c, rfl, rfl⟩))
        · exact congrArg (fun r => Quot.mk _ (inl r)) (Quot.sound (.inr ⟨inl (m, i), rfl, rfl⟩))
        · exact congrArg (fun r => Quot.mk _ (inl r)) (Quot.sound (.inr ⟨inr p, rfl, rfl⟩)))
    left_inv := by
      rintro ⟨r | r⟩
      exacts [by rcases r with ⟨r | r⟩ <;> rfl, rfl]
    right_inv := by
      rintro ⟨r | r⟩
      exacts [rfl, by rcases r with ⟨r | r⟩ <;> rfl]
  }
  let eZ : Quot ((f.comp g).SeamJoined h) ≃ Quot (f.SeamJoined (g.comp h)) := {
    toFun := Quot.lift
      (Sum.elim
        (Quot.lift
          (Sum.elim (fun z => Quot.mk _ (inl z)) fun z => Quot.mk _ (inr (Quot.mk _ (inl z))))
          (by rintro _ _ ⟨m, rfl, rfl⟩; exact Quot.sound ⟨m, rfl, rfl⟩))
        fun z => Quot.mk _ (inr (Quot.mk _ (inr z)))) (by
        rintro _ _ ⟨m, rfl, rfl⟩
        exact congrArg (fun r => Quot.mk _ (inr r)) (Quot.sound ⟨m, rfl, rfl⟩))
    invFun := Quot.lift
      (Sum.elim (fun z => Quot.mk _ (inl (Quot.mk _ (inl z))))
        (Quot.lift
          (Sum.elim (fun z => Quot.mk _ (inl (Quot.mk _ (inr z)))) fun z => Quot.mk _ (inr z))
          (by rintro _ _ ⟨m, rfl, rfl⟩; exact Quot.sound ⟨m, rfl, rfl⟩))) (by
        rintro _ _ ⟨m, rfl, rfl⟩
        exact congrArg (fun r => Quot.mk _ (inl r)) (Quot.sound ⟨m, rfl, rfl⟩))
    left_inv := by
      rintro ⟨r | r⟩
      exacts [by rcases r with ⟨r | r⟩ <;> rfl, rfl]
    right_inv := by
      rintro ⟨r | r⟩
      exacts [rfl, by rcases r with ⟨r | r⟩ <;> rfl]
  }
  refine ⟨eZ, eR, ?_, ?_, fun C => ?_, fun C => ?_⟩
  · rintro (m | m) <;> rfl
  · rintro (c | c | ⟨⟨z | z⟩, i⟩ | p)
    exacts [rfl, rfl, by rcases z with ⟨z | z⟩ <;> rfl, rfl, rfl]
  · have hfg : (f.comp g).euler = fun D => fiberSum (Sum.elim f.euler g.euler) (Quot.mk _) D -
        fiberSum (fun _ => (1 : ℤ)) (f.middleRegion g) D := rfl
    have hgh : (g.comp h).euler = fun D => fiberSum (Sum.elim g.euler h.euler) (Quot.mk _) D -
        fiberSum (fun _ => (1 : ℤ)) (g.middleRegion h) D := rfl
    have hm : ∀ x, ((fun D => Quot.mk (f.RegionJoined (g.comp h)) (inr D)) ∘ g.middleRegion h) x =
        eR ((f.comp g).middleRegion h x) := by
      rintro (x | i)
      exacts [rfl, (Quot.sound (.inr ⟨inr (inl i), rfl, rfl⟩)).symm]
    show fiberSum (Sum.elim f.euler (g.comp h).euler) _ _ - fiberSum _ _ _ =
      fiberSum (Sum.elim (f.comp g).euler h.euler) _ C - fiberSum _ _ C
    erw [fiberSum_elim, fiberSum_elim, hfg, hgh, fiberSum_sub, fiberSum_sub, fiberSum_fiberSum,
      fiberSum_fiberSum, fiberSum_fiberSum, fiberSum_fiberSum, fiberSum_elim, fiberSum_elim]
    erw [fiberSum_read eR f.euler _ (((Quot.mk _ ∘ inl) ∘ Quot.mk _) ∘ inl) fun _ => rfl,
      fiberSum_read eR g.euler _ (((Quot.mk _ ∘ inl) ∘ Quot.mk _) ∘ inr) fun _ => rfl,
      fiberSum_read eR h.euler _ (Quot.mk _ ∘ inr) fun _ => rfl,
      fiberSum_read eR (fun _ => (1 : ℤ)) (f.middleRegion (g.comp h))
        ((Quot.mk _ ∘ inl) ∘ f.middleRegion g) fun _ => rfl,
      fiberSum_read eR (fun _ => (1 : ℤ)) _ ((f.comp g).middleRegion h) hm]
    have key : ∀ a b c p q : ℤ, a + (b + c - q) - p = a + b - p + c - q := fun _ _ _ _ _ => by ring
    exact key _ _ _ _ _
  · have hfg : (f.comp g).dots = fun D => fiberSum (Sum.elim f.dots g.dots) (Quot.mk _) D := rfl
    have hgh : (g.comp h).dots = fun D => fiberSum (Sum.elim g.dots h.dots) (Quot.mk _) D := rfl
    show fiberSum (Sum.elim f.dots (g.comp h).dots) _ _ =
      fiberSum (Sum.elim (f.comp g).dots h.dots) _ C
    erw [fiberSum_elim, fiberSum_elim, hfg, hgh, fiberSum_fiberSum, fiberSum_fiberSum,
      fiberSum_elim, fiberSum_elim]
    erw [fiberSum_read eR f.dots _ (((Quot.mk _ ∘ inl) ∘ Quot.mk _) ∘ inl) fun _ => rfl,
      fiberSum_read eR g.dots _ (((Quot.mk _ ∘ inl) ∘ Quot.mk _) ∘ inr) fun _ => rfl,
      fiberSum_read eR h.dots _ (Quot.mk _ ∘ inr) fun _ => rfl]
    exact (add_assoc _ _ _).symm

end TangleSurface

end FurtherTheory

end
