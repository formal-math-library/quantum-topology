/-
Protected stabilisers as the groups of holed surfaces.
-/
import Canon.Lemmas.StableMappingClass.Closing.Protected.Cut
import Canon.Lemmas.StableMappingClass.Closing.NormalForm

/-!
# Protected stabilisers and holed surfaces

The group of a surface of genus `h` with `k + 1` holes sits in the free group of genus `k + h` as
the surface cut along the protected handles, the hole `0` going to the inverse of the cut word.
Gluing a one-holed torus on each other hole turns a framed automorphism normalised at the hole `0`
into an element of the protected stabiliser, and this is an isomorphism.

## Main results

* `StableMappingClass.Closing.gluedAut`: the gluing homomorphism.
* `StableMappingClass.Closing.protectedEquiv`: the protected stabiliser is the disc group.
-/

open Surface Surface.Johnson
open StableMappingClass.Boundaries

noncomputable section

namespace StableMappingClass.Closing

variable {h k : ℕ}

variable (h k) in
/-- The coordinates of the cut surface inside the group of the holed surface. -/
def cutToHoled : CutGroup h k →* holedGroup h k :=
  FreeGroup.lift (Sum.elim (fun s => FreeGroup.of (Sum.inl s)) fun j => circle h k j.succ)

variable (h k) in
/-- The handle generators of the cut surface, as a homomorphism. -/
def cutHandleHom : FreeGroup (Fin h ⊕ Fin h) →* CutGroup h k :=
  FreeGroup.map Sum.inl

/-- The cut word is the product of the holes times the handles. -/
theorem cutWord_eq : cutWord h k =
    (List.ofFn fun j : Fin k => (FreeGroup.of (Sum.inr j) : CutGroup h k)).prod *
      cutHandleHom h k (surfaceRelator h) := by
  rw [cutWord, cutHandleHom, surfaceRelator, map_list_prod, List.map_ofFn]
  congr 2

variable (h k) in
/-- The holed surface read in the coordinates of the cut surface. -/
def holedToCut : holedGroup h k →* CutGroup h k :=
  liftHom (fun s => FreeGroup.of (Sum.inl s))
    (Fin.cases (cutWord h k)⁻¹ fun j => FreeGroup.of (Sum.inr j))

/-- On all loops of holes. -/
theorem holedToCut_circle (i : Fin (k + 1)) :
    holedToCut h k (circle h k i) =
      Fin.cases (cutWord h k)⁻¹ (fun j => FreeGroup.of (Sum.inr j)) i := by
  refine liftHom_circle _ _ ?_ i
  rw [List.ofFn_succ, List.prod_cons]
  simp only [Fin.cases_zero, Fin.cases_succ]
  rw [cutWord_eq, mul_inv_rev, show FreeGroup.lift (fun s => (FreeGroup.of (Sum.inl s) :
      CutGroup h k)) (surfaceRelator h) = cutHandleHom h k (surfaceRelator h) from
    DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift fun s =>
      (FreeGroup.of (Sum.inl s) : CutGroup h k)) (cutHandleHom h k) fun s => by
        simp [cutHandleHom]) _]
  simp [mul_assoc]

/-- The cut word is the inverse of the loop of the hole `0`. -/
theorem cutToHoled_cutWord : cutToHoled h k (cutWord h k) = (circle h k 0)⁻¹ := by
  have e : (List.ofFn (fun j : Fin k => circle h k j.succ)).prod =
      (circle h k 0)⁻¹ * (handleProd h k)⁻¹ := by
    have := handleProd_mul_prod_circle (g := h) (p := k)
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc] at this
    rw [eq_inv_of_mul_eq_one_right this, mul_inv_rev]
  rw [cutWord_eq, map_mul, map_list_prod, List.map_ofFn]
  have e' : cutToHoled h k (cutHandleHom h k (surfaceRelator h)) = handleProd h k :=
    DFunLike.congr_fun (FreeGroup.ext_hom ((cutToHoled h k).comp (cutHandleHom h k))
      (handleHom h k) fun s => by simp [cutToHoled, cutHandleHom, handleHom]) _
  rw [e', show (cutToHoled h k ∘ fun j : Fin k => (FreeGroup.of (Sum.inr j) : CutGroup h k)) =
    fun j => circle h k j.succ from funext fun j => by simp [cutToHoled], e]
  simp

/-- The two changes of coordinates are inverse. -/
theorem holedToCut_cutToHoled (x : CutGroup h k) : holedToCut h k (cutToHoled h k x) = x := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom ((holedToCut h k).comp (cutToHoled h k))
    (MonoidHom.id _) ?_) x
  rintro (s | j)
  · simp [cutToHoled, holedToCut]
  · simp [cutToHoled, holedToCut_circle]

/-- The two changes of coordinates are inverse. -/
theorem cutToHoled_holedToCut (y : holedGroup h k) : cutToHoled h k (holedToCut h k y) = y := by
  refine DFunLike.congr_fun (holedGroup_hom_ext (f := (cutToHoled h k).comp (holedToCut h k))
    (f' := MonoidHom.id _) ?_ ?_) y
  · intro s; simp [cutToHoled, holedToCut]
  · intro i
    rw [MonoidHom.comp_apply, holedToCut_circle]
    induction i using Fin.cases with
    | zero => simp [cutToHoled_cutWord]
    | succ j => simp [cutToHoled]

variable (h k) in
/-- The holed surface inside the surface of genus `k + h`. -/
def holedToWhole : holedGroup h k →* WholeGroup h k :=
  (cutHom h).comp (holedToCut h k)

/-- The holed surface sits injectively. -/
theorem injective_holedToWhole : Function.Injective (holedToWhole h k) := fun x y hxy => by
  simpa [cutToHoled_holedToCut] using
    congrArg (cutToHoled h k) (injective_cutHom h (show cutHom h _ = cutHom h _ from hxy))

/-- The range is the cut surface. -/
theorem range_holedToWhole : (holedToWhole h k).range = (cutHom h (k := k)).range :=
  le_antisymm (fun _ ⟨y, hy⟩ => ⟨_, hy⟩) fun _ ⟨x, hx⟩ =>
    ⟨cutToHoled h k x, by simp [holedToWhole, holedToCut_cutToHoled, hx]⟩

/-- The loop of a glued hole. -/
theorem holedToWhole_circle_succ (j : Fin k) :
    holedToWhole h k (circle h k j.succ) = holeLoop h j := by
  simp [holedToWhole, holedToCut_circle, cutGen]

/-- The relator in terms of the hole `0`. -/
theorem surfaceRelator_eq_circle :
    surfaceRelator (k + h) = sufA h 0 * (holedToWhole h k (circle h k 0))⁻¹ := by
  rw [surfaceRelator_eq_cutWord]
  simp [holedToWhole, holedToCut_circle]

/-- Two homomorphisms equal on the cut surface and the crossing loops are equal. -/
theorem whole_hom_ext {M : Type*} [Group M] {f f' : WholeGroup h k →* M}
    (h₁ : ∀ y, f (holedToWhole h k y) = f' (holedToWhole h k y))
    (h₂ : ∀ j, f (crossLoop h j) = f' (crossLoop h j)) : f = f' := by
  refine MonoidHom.eq_of_eqOn_dense (closure_cutGen_crossLoop (h := h) (k := k)) ?_
  rintro _ (⟨x, rfl⟩ | ⟨j, rfl⟩)
  · simpa [holedToWhole, holedToCut_cutToHoled] using h₁ (cutToHoled h k (FreeGroup.of x))
  · exact h₂ j

/-- The endomorphism of gluing one-holed tori on the holes other than `0`. -/
def gluedEnd (s : framedAut h k) : WholeGroup h k →* WholeGroup h k :=
  (FreeGroup.lift (Sum.elim
      (fun x => holedToWhole h k (s.1.right (cutToHoled h k (FreeGroup.of x))))
      fun j => (holedToWhole h k (s.1.left j.succ))⁻¹ * crossLoop h j)).comp
    (MulEquiv.ofBijective _ (bijective_cutFullHom h (k := k))).symm.toMonoidHom

/-- On the cut surface it is the automorphism. -/
theorem gluedEnd_holedToWhole (s : framedAut h k) (y : holedGroup h k) :
    gluedEnd s (holedToWhole h k y) = holedToWhole h k (s.1.right y) := by
  have e : (MulEquiv.ofBijective _ (bijective_cutFullHom h (k := k))).symm
      (holedToWhole h k y) = FreeGroup.map Sum.inl (holedToCut h k y) := by
    rw [MulEquiv.symm_apply_eq, MulEquiv.ofBijective_apply, cutFullHom_map]
    rfl
  rw [gluedEnd, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e]
  conv_rhs => rw [← cutToHoled_holedToCut y]
  generalize holedToCut h k y = x
  refine DFunLike.congr_fun (f := (FreeGroup.lift _).comp (FreeGroup.map Sum.inl))
    (g := (holedToWhole h k).comp (s.1.right.toMonoidHom.comp (cutToHoled h k))) ?_ x
  exact FreeGroup.ext_hom _ _ fun a => by simp

/-- A crossing loop is moved by the framing. -/
theorem gluedEnd_crossLoop (s : framedAut h k) (j : Fin k) :
    gluedEnd s (crossLoop h j) = (holedToWhole h k (s.1.left j.succ))⁻¹ * crossLoop h j := by
  have e : (MulEquiv.ofBijective _ (bijective_cutFullHom h (k := k))).symm (crossLoop h j) =
      FreeGroup.of (Sum.inr j) := by
    rw [MulEquiv.symm_apply_eq, MulEquiv.ofBijective_apply]
    simp [cutFullHom]
  rw [gluedEnd, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e]
  simp

/-- Gluing is multiplicative. -/
theorem gluedEnd_mul (s t : framedAut h k) : gluedEnd (s * t) = (gluedEnd s).comp (gluedEnd t) :=
  whole_hom_ext (fun y => by simp [gluedEnd_holedToWhole, MulAut.mul_apply]) fun j => by
    simp [gluedEnd_crossLoop, gluedEnd_holedToWhole, mul_assoc]

/-- Gluing of the identity. -/
theorem gluedEnd_one : gluedEnd (1 : framedAut h k) = MonoidHom.id _ :=
  whole_hom_ext (fun y => by simp [gluedEnd_holedToWhole]) fun j => by simp [gluedEnd_crossLoop]

variable (h k) in
/-- Gluing one-holed tori on the holes other than `0`. -/
def gluedHom : framedAut h k →* MulAut (WholeGroup h k) where
  toFun s :=
    { toFun := gluedEnd s
      invFun := gluedEnd s⁻¹
      left_inv := fun y => by
        have := DFunLike.congr_fun (gluedEnd_mul s⁻¹ s) y
        rw [inv_mul_cancel, gluedEnd_one] at this
        exact this.symm
      right_inv := fun y => by
        have := DFunLike.congr_fun (gluedEnd_mul s s⁻¹) y
        rw [mul_inv_cancel, gluedEnd_one] at this
        exact this.symm
      map_mul' := map_mul _ }
  map_one' := MulEquiv.ext fun y => DFunLike.congr_fun gluedEnd_one y
  map_mul' s t := MulEquiv.ext fun y => DFunLike.congr_fun (gluedEnd_mul s t) y

/-- The value of the gluing. -/
@[simp]
theorem gluedHom_apply (s : framedAut h k) (y : WholeGroup h k) :
    gluedHom h k s y = gluedEnd s y := rfl

/-- A glued automorphism fixes the products of protected `a j`. -/
theorem gluedEnd_sufA (s : framedAut h k) (m : ℕ) :
    gluedEnd s (sufA h m) = sufA h m := by
  suffices ∀ d m : ℕ, k ≤ m + d → gluedEnd s (sufA h m) = sufA h m from this k m (by omega)
  intro d
  induction d with
  | zero => intro m hm; simp [sufA_of_le h (by omega : k ≤ m)]
  | succ d ih =>
    intro m hm
    by_cases hmk : k ≤ m
    · simp [sufA_of_le h hmk]
    · obtain ⟨j, rfl⟩ : ∃ j : Fin k, j.1 = m := ⟨⟨m, by omega⟩, rfl⟩
      have hQ := ih (j.1 + 1) (by omega)
      have hc := gluedEnd_holedToWhole s (circle h k j.succ)
      rw [s.2, map_mul, map_mul, map_inv, holedToWhole_circle_succ] at hc
      have key : gluedEnd s ((crossLoop h j)⁻¹ * holeLoop h j * crossLoop h j) =
          (crossLoop h j)⁻¹ * holeLoop h j * crossLoop h j := by
        simp [map_mul, map_inv, gluedEnd_crossLoop, hc, mul_assoc]
      have e : (crossLoop h j)⁻¹ * holeLoop h j * crossLoop h j =
          (sufA h (j.1 + 1))⁻¹ * (genA (Fin.castAdd h j))⁻¹ * sufA h (j.1 + 1) := by
        simp [crossLoop, holeLoop, mul_assoc]
      rw [e, map_mul, map_mul, map_inv, map_inv, hQ, mul_left_inj, mul_right_inj,
        inv_inj] at key
      rw [sufA_eq_genA_mul, map_mul, hQ, key]

/-- A glued automorphism normalised at `0` is in the protected stabiliser. -/
theorem gluedHom_mem {s : framedAut h k} (hs : s ∈ normalisedAut h k 0) :
    gluedHom h k s ∈ protectedStabilizer (k + h) k := by
  refine mem_protectedStabilizer.2 ⟨?_, fun i hi => ?_⟩
  · rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, gluedHom_apply, surfaceRelator_eq_circle,
      map_mul, map_inv, gluedEnd_sufA, gluedEnd_holedToWhole, apply_circle_of_mem hs]
  · obtain ⟨j, rfl⟩ : ∃ j : Fin k, Fin.castAdd h j = i := ⟨⟨i.1, hi⟩, rfl⟩
    have e := gluedEnd_sufA (h := h) s j.1
    rw [sufA_eq_genA_mul, map_mul, gluedEnd_sufA, mul_left_inj] at e
    exact e

variable (h k) in
/-- Gluing, into the protected stabiliser. -/
def gluedAut : normalisedAut h k 0 →* protectedStabilizer (k + h) k :=
  ((gluedHom h k).comp (normalisedAut h k 0).subtype).codRestrict _ fun s => gluedHom_mem s.2

/-- A framed automorphism is determined by what is glued from it, up to its conjugator at `0`. -/
theorem gluedHom_injOn {s t : framedAut h k} (hst : gluedHom h k s = gluedHom h k t)
    (h0 : s.1.left 0 = t.1.left 0) : s = t := by
  have hr : ∀ y, s.1.right y = t.1.right y := fun y => injective_holedToWhole <| by
    rw [← gluedEnd_holedToWhole, ← gluedEnd_holedToWhole, ← gluedHom_apply, hst, gluedHom_apply]
  refine framedAut_ext (fun i => ?_) fun x => hr _
  induction i using Fin.cases with
  | zero => exact h0
  | succ j =>
    have e := gluedEnd_crossLoop s j
    rw [← gluedHom_apply, hst, gluedHom_apply, gluedEnd_crossLoop, mul_left_inj, inv_inj] at e
    exact injective_holedToWhole e.symm

/-- Gluing is injective on normalised framed automorphisms. -/
theorem injective_gluedAut : Function.Injective (gluedAut h k) := fun s t hst =>
  Subtype.ext (gluedHom_injOn (congrArg Subtype.val hst) (s.2.trans t.2.symm))

/-- Every element of the protected stabiliser is glued. -/
theorem surjective_gluedAut : Function.Surjective (gluedAut h k) := by
  rintro ⟨θ, hθ⟩
  have hmem : ∀ η ∈ protectedStabilizer (k + h) k, ∀ y, η (holedToWhole h k y) ∈
      (holedToWhole h k).range := fun η hη y => by
    rw [range_holedToWhole]; exact map_cutHom_mem_range hη _
  choose F hF using fun (η : protectedStabilizer (k + h) k) y => hmem η.1 η.2 y
  let φ : MulAut (holedGroup h k) :=
    { toFun := F ⟨θ, hθ⟩
      invFun := F ⟨θ, hθ⟩⁻¹
      left_inv := fun y => injective_holedToWhole <| by rw [hF, hF]; simp
      right_inv := fun y => injective_holedToWhole <| by rw [hF, hF]; simp
      map_mul' := fun y z => injective_holedToWhole <| by
        rw [hF, map_mul, map_mul, map_mul, hF, hF] }
  have hφ : ∀ y, holedToWhole h k (φ y) = θ (holedToWhole h k y) := hF ⟨θ, hθ⟩
  choose u hu using fun j => (range_holedToWhole (h := h) (k := k)).symm ▸
    crossLoop_mul_map_inv_mem_range hθ j
  let w : Fin (k + 1) → holedGroup h k := Fin.cases 1 u
  have hR : θ (surfaceRelator (k + h)) = surfaceRelator (k + h) := by
    simpa [MulAction.mem_stabilizer_iff, MulAut.smul_def] using
      (mem_protectedStabilizer.1 hθ).1
  have hc : ∀ i, φ (circle h k i) = (w i)⁻¹ * circle h k i * w i := by
    intro i
    refine injective_holedToWhole ?_
    rw [hφ]
    induction i using Fin.cases with
    | zero =>
      rw [surfaceRelator_eq_circle, map_mul, map_sufA hθ, map_inv, mul_right_inj, inv_inj] at hR
      simp [w, hR]
    | succ j =>
      simp only [w, Fin.cases_succ, map_mul, map_inv, holedToWhole_circle_succ, hu]
      have e : holeLoop h j = crossLoop h j *
          ((sufA h (j.1 + 1))⁻¹ * (genA (Fin.castAdd h j))⁻¹ * sufA h (j.1 + 1)) *
            (crossLoop h j)⁻¹ := by
        simp [crossLoop, holeLoop, mul_assoc]
      have hfix : θ ((sufA h (j.1 + 1))⁻¹ * (genA (Fin.castAdd h j))⁻¹ * sufA h (j.1 + 1)) =
          (sufA h (j.1 + 1))⁻¹ * (genA (Fin.castAdd h j))⁻¹ * sufA h (j.1 + 1) := by
        simp [map_sufA hθ, (mem_protectedStabilizer.1 hθ).2 (Fin.castAdd h j) j.2]
      rw [e, map_mul, map_mul, map_inv, hfix]
      simp [mul_assoc]
  refine ⟨⟨⟨⟨w, φ⟩, hc⟩, by simp [w]⟩, Subtype.ext (MulEquiv.toMonoidHom_injective ?_)⟩
  refine whole_hom_ext (fun y => (gluedEnd_holedToWhole _ y).trans (hφ y)) fun j =>
    (gluedEnd_crossLoop _ j).trans ?_
  simp [w, hu, mul_assoc]

variable (h k) in
/-- The protected stabiliser is the group of the holed surface. -/
def protectedEquiv : discGroup h k ≃* protectedStabilizer (k + h) k :=
  (normalisedEquiv h k 0).symm.trans
    (MulEquiv.ofBijective (gluedAut h k) ⟨injective_gluedAut, surjective_gluedAut⟩)

/-- The value on a normalised representative. -/
theorem protectedEquiv_normalised (s : normalisedAut h k 0) :
    (protectedEquiv h k (normalisedEquiv h k 0 s)).1 = gluedHom h k s := by
  simp [protectedEquiv, gluedAut]

end StableMappingClass.Closing
