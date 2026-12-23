/-
Linear combinations of fields are fields in modules.
-/
import Canon.Lemmas.StatementNotions.PLFields.Linear
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Finsupp.ToDFinsupp

/-!
# Linear combinations of fields are fields in modules

Let `K[X; c]` be the linear combinations of the fields on `X` with boundary value `c`.

* `PLBlob.SystemOfFields.combinationsMap`: homeomorphisms act by linear maps.
* `PLBlob.SystemOfFields.combinationsSumEquiv_single`,
  `PLBlob.SystemOfFields.combinationsSumEquiv_map`: the isomorphism from `K[X ⊔ Y; c ⊔ d]` to
  `K[X; c] ⊗ K[Y; d]` takes a field to the tensor product of its restrictions, and it is natural for
  homeomorphisms.
* `PLBlob.SystemOfFields.glueCombinations`: gluing is an injective linear map on the direct sum over
  the fields on the seam.
-/

open Set TensorProduct DirectSum

universe w

noncomputable section

namespace PLBlob.SystemOfFields

variable {n k l : ℕ} (S : SystemOfFields n) (K : Type w) [CommRing K]

/-- Homeomorphisms respect restrictions. -/
theorem restricts_map_map {Z Z' : Manifold l} {X X' : Manifold k} {f : Z → X} {f' : Z' → X'}
    (e : X.Homeo X') (e' : Z.Homeo Z') (h : ∀ p, f' (e' p) = e (f p)) {x : S.Field X}
    {z : S.Field Z} (hx : S.Restricts f x z) : S.Restricts f' (S.map e x) (S.map e' z) := by
  have h' := S.restricts_comp (S.restricts_comp (S.restricts_map e x) hx)
    (S.restricts_map_symm e' z)
  have : (e ∘ f) ∘ e'.symm = f' := funext fun p => by
    rw [Function.comp_apply, Function.comp_apply, ← h, e'.apply_symm_apply]
  rwa [this] at h'

/-- The bijection of fields that a homeomorphism gives. -/
def mapEquiv {X X' : Manifold k} (e : X.Homeo X') : S.Field X ≃ S.Field X' where
  toFun := S.map e
  invFun := S.map e.symm
  left_inv x := by
    rw [← S.map_trans]
    exact (congrArg (S.map · x) (PLHomeo.ext e.symm_apply_apply)).trans (S.map_refl x)
  right_inv x := by
    rw [← S.map_trans]
    exact (congrArg (S.map · x) (PLHomeo.ext e.apply_symm_apply)).trans (S.map_refl x)

/-- A homeomorphism acts on the linear combinations of fields, and on their boundary value. -/
def combinationsMap {X X' : Manifold (k + 1)} (e : X.Homeo X') (c : S.Field X.boundary) :
    S.Combinations K c ≃ₗ[K] S.Combinations K (S.map e.boundary c) :=
  Finsupp.domLCongr <| (S.mapEquiv e).subtypeEquiv fun x => by
    rw [← (S.mapEquiv e.boundary).injective.eq_iff]
    exact (S.bd_map e x ▸ Iff.rfl)

/-- Homeomorphisms respect the restriction of boundary values. -/
theorem restricts_boundary_map {X Z X₁ Z₁ : Manifold (k + 1)} {i : X → Z}
    {i' : X.boundary → Z.boundary} (hi : ∀ p, Z.incl (i' p) = i (X.incl p)) {i₁ : X₁ → Z₁}
    {i₁' : X₁.boundary → Z₁.boundary} (hi₁ : ∀ p, Z₁.incl (i₁' p) = i₁ (X₁.incl p))
    {e : X.Homeo X₁} {e' : Z.Homeo Z₁} (he : ∀ p, i₁ (e p) = e' (i p)) {b : S.Field Z.boundary}
    {c : S.Field X.boundary} (hc : S.Restricts i' b c) :
    S.Restricts i₁' (S.map e'.boundary b) (S.map e.boundary c) :=
  S.restricts_map_map _ _ (fun p => Z₁.incl_injective <| by
    rw [hi₁, Manifold.incl_boundary, he, Manifold.incl_boundary, hi]) hc

section sum

variable {X Y Z : Manifold (k + 1)} {i : X → Z} {j : Y → Z} {i' : X.boundary → Z.boundary}
  {j' : Y.boundary → Z.boundary} {b : S.Field Z.boundary} {c : S.Field X.boundary}
  {d : S.Field Y.boundary} (h : Manifold.IsSum i j) (h' : Manifold.IsSum i' j')
  (hi : ∀ p, Z.incl (i' p) = i (X.incl p)) (hj : ∀ p, Z.incl (j' p) = j (Y.incl p))
  (hc : S.Restricts i' b c) (hd : S.Restricts j' b d)

/-- A field on a disjoint union is the tensor product of its restrictions to the summands. -/
theorem combinationsSumEquiv_single {x : {x // S.bd x = c}} {y : {y // S.bd y = d}}
    {z : {z // S.bd z = b}} (hx : S.Restricts i z.1 x.1) (hy : S.Restricts j z.1 y.1) (r : K) :
    S.combinationsSumEquiv K h h' hi hj hc hd (.single z r) = .single x r ⊗ₜ .single y 1 := by
  have e : S.boundarySumEquiv h h' hi hj hc hd z = (x, y) :=
    Prod.ext (Subtype.ext (S.restricts_unique (S.restricts_left h z) hx))
      (Subtype.ext (S.restricts_unique (S.restricts_right h z) hy))
  simp [combinationsSumEquiv, e, finsuppTensorFinsupp'_symm_single_eq_tmul_single_one]

variable {X₁ Y₁ Z₁ : Manifold (k + 1)} {i₁ : X₁ → Z₁} {j₁ : Y₁ → Z₁}
  {i₁' : X₁.boundary → Z₁.boundary} {j₁' : Y₁.boundary → Z₁.boundary}

/-- The isomorphism of a disjoint union is **natural** for homeomorphisms. -/
theorem combinationsSumEquiv_map (h₁ : Manifold.IsSum i₁ j₁) (h₁' : Manifold.IsSum i₁' j₁')
    (hi₁ : ∀ p, Z₁.incl (i₁' p) = i₁ (X₁.incl p)) (hj₁ : ∀ p, Z₁.incl (j₁' p) = j₁ (Y₁.incl p))
    {e : X.Homeo X₁} {e' : Y.Homeo Y₁} {e'' : Z.Homeo Z₁} (he : ∀ p, i₁ (e p) = e'' (i p))
    (he' : ∀ p, j₁ (e' p) = e'' (j p)) (u : S.Combinations K b) :
    S.combinationsSumEquiv K h₁ h₁' hi₁ hj₁ (S.restricts_boundary_map hi hi₁ he hc)
        (S.restricts_boundary_map hj hj₁ he' hd) (S.combinationsMap K e'' b u) =
      TensorProduct.map (S.combinationsMap K e c).toLinearMap (S.combinationsMap K e' d).toLinearMap
        (S.combinationsSumEquiv K h h' hi hj hc hd u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single z r =>
    let p := S.boundarySumEquiv h h' hi hj hc hd z
    rw [S.combinationsSumEquiv_single K h h' hi hj hc hd (x := p.1) (y := p.2)
      (S.restricts_left h z) (S.restricts_right h z)]
    simp only [combinationsMap, Finsupp.domLCongr_single, TensorProduct.map_tmul,
      LinearEquiv.coe_coe]
    exact S.combinationsSumEquiv_single K _ _ _ _ _ _
      (S.restricts_map_map _ _ he (S.restricts_left h z))
      (S.restricts_map_map _ _ he' (S.restricts_right h z)) r

end sum

section glue

variable {X W : Manifold (k + 1)} (g : Gluing X W)

/-- The fields on `X` that restrict to `y` on both copies of the seam. -/
abbrev SeamField (y : S.Field g.seam) : Type :=
  {x // S.Restricts (X.incl ∘ g.fst) x y ∧ S.Restricts (X.incl ∘ g.snd) x y}

/-- A field on `X` with equal restrictions to the two copies of the seam is determined by the glued
field. -/
theorem glue_injective : Function.Injective fun p : Σ y, S.SeamField g y =>
    (S.glueEquiv g ⟨p.2.1, p.1, p.2.2⟩).1 := by
  rintro ⟨y, x, hx⟩ ⟨y', x', hx'⟩ h
  obtain rfl : x = x' := congrArg Subtype.val ((S.glueEquiv g).injective (Subtype.ext h))
  obtain rfl : y = y' := S.restricts_unique hx.1 hx'.1
  rfl

/-- Gluing, as a linear map on the direct sum over the fields on the seam. -/
def glueCombinations : (⨁ y : S.Field g.seam, S.SeamField g y →₀ K) →ₗ[K] S.Field W →₀ K :=
  Finsupp.lmapDomain K K (fun p : Σ y, S.SeamField g y => (S.glueEquiv g ⟨p.2.1, p.1, p.2.2⟩).1) ∘ₗ
    (sigmaFinsuppLequivDFinsupp K).symm.toLinearMap

open scoped Classical in
/-- Linear combinations of fields are glued field by field. -/
theorem glueCombinations_lof_single {y : S.Field g.seam} {x : S.SeamField g y} {w : S.Field W}
    (hw : S.Restricts g.proj w x.1) (r : K) :
    S.glueCombinations K g (DirectSum.lof K _ (fun y => S.SeamField g y →₀ K) y (.single x r)) =
      .single w r := by
  have h : (sigmaFinsuppLequivDFinsupp K).symm
      (DirectSum.lof K _ (fun y => S.SeamField g y →₀ K) y (.single x r)) = .single ⟨y, x⟩ r :=
    (LinearEquiv.symm_apply_eq _).2
      (sigmaFinsuppEquivDFinsupp_single (⟨y, x⟩ : Σ y, S.SeamField g y) r).symm
  rw [glueCombinations, LinearMap.comp_apply, LinearEquiv.coe_coe, h, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  exact congrArg (Finsupp.single · r)
    (S.eq_of_restricts_surjective g.proj_surjective (S.restricts_glueEquiv g _) hw)

/-- Gluing is **injective** on linear combinations of fields. -/
theorem glueCombinations_injective : Function.Injective (S.glueCombinations K g) :=
  (Finsupp.mapDomain_injective (S.glue_injective g)).comp (LinearEquiv.injective _)

end glue

end PLBlob.SystemOfFields

end
