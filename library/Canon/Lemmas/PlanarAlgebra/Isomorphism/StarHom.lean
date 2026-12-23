/-
Isomorphisms of shaded planar algebras and of their presentations on labelled tangles.
-/
import Canon.Lemmas.SharedLemmas.PresentationOperations.Operations
import Canon.Lemmas.PlanarAlgebra.Isomorphism.Values
import Canon.PlanarAlgebra.PlanarHom

/-!
# Isomorphisms of shaded planar algebras and of presentations

A calculus of cups, caps and insertions with the properties of a subfactor planar algebra gives the
operations of a shaded planar algebra and a presentation on labelled tangles. The shaded planar
algebras of two calculi are isomorphic exactly when the presentations are.

## Main results

* `FurtherTheorems.PlanarIso.exists_isStarHom_of_isPlanarHom`: from the presentations to the
  operations.
* `FurtherTheorems.PlanarIso.exists_isPlanarHom_presentation`: from the operations to the
  presentations.
-/

namespace FurtherTheorems.PlanarIso

open SharedLemmas.PresentedBoxes (boxesEquiv boxesEquiv_mul boxesEquiv_star boxesEquiv_unit
  operations)
open PlanarAlgebraB PlanarEmbedding PlanarEmbedding.SubfactorCalculus
open ShadedPlanar (Colour IsStarHom)

universe u v

variable {W : Bool → Type u} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  {W' : Bool → Type v} [∀ s, AddCommGroup (W' s)] [∀ s, Module ℂ (W' s)]
  {K : SubfactorCalculus W} {K' : SubfactorCalculus W'}

/-- **An isomorphism of presentations is one of shaded planar algebras.** -/
theorem exists_isStarHom_of_isPlanarHom (Γ : ∀ k, K.EndBox k ≃⋆ₐ[ℂ] K'.EndBox k)
    (hΓ : K.presentation.IsPlanarHom K'.presentation fun k =>
      (Γ k).toAlgEquiv.toLinearMap) :
    ∃ F, IsStarHom (operations K) (operations K') F ∧ ∀ c, Function.Bijective (F c) := by
  set x : ∀ k, K.EndBox k → W false := fun k l => EndBox.val l
  set x' : ∀ k, K.EndBox k → W' false := fun k l => EndBox.val (Γ k l)
  have hx : ∀ k l, x k l ∈ K.gr false (k + k) := fun k l => EndBox.val_mem l
  have hx' : ∀ k l, x' k l ∈ K'.gr false (k + k) := fun k l => EndBox.val_mem (Γ k l)
  set R := valuePairs K.toSliceCalculus K'.toSliceCalculus x x'
  have hR : IsCorrespondence K.toSliceCalculus K'.toSliceCalculus R :=
    isCorrespondence_valuePairs hx hx'
  have hlabel : ∀ k (l : K.EndBox k), (EndBox.val l, EndBox.val (Γ k l)) ∈ R false (k + k) :=
    fun k l => label_mem_valuePairs hx hx' l
  -- on the unshaded boxes the correspondence is the given isomorphism
  have hgraph : ∀ {n : ℕ} {z : W false × W' false}, z ∈ R false (2 * n) →
      ∃ l : K.EndBox n, (EndBox.val l, EndBox.val (Γ n l)) = z := by
    intro n z hz
    rw [two_mul] at hz
    refine map_mem_of_mem_valuePairs (S := LinearMap.range
      (EndBox.val.prod (EndBox.val ∘ₗ (Γ n).toAlgEquiv.toLinearMap))) LinearMap.id
      (fun w hw => ?_) hz
    have hv : Valid false n ((nestCaps n).map (Slice.shift n) ++ w) n :=
      ((((valid_nestCaps (L := K.EndBox) (PlanarAlgebraB.shade false n) 0 n).shift 0).cast
        (by omega) (by omega)).append (hw.add_right n)).cast rfl (Nat.zero_add n)
    have h1 := hΓ.2 n (TangleB.ofWord _ hv)
    simp only [presentation_of, valHom_box, TangleB.relabel_ofWord] at h1
    refine ⟨K.valHom n (TangleB.ofWord _ hv),
      Prod.ext (tangleOp_caps_append K.toSliceCalculus hx hw) ?_⟩
    refine (congrArg EndBox.val h1).trans
      (Eq.trans ?_ (tangleOp_caps_append K'.toSliceCalculus hx' hw))
    exact tangleOp_map_relabel K'.toSliceCalculus (fun _ l => EndBox.val l) (fun k l => Γ k l) _ _
  have h0 : ∀ {n : ℕ} {z : W false × W' false}, z ∈ R false (2 * n) → (z.1 = 0 ↔ z.2 = 0) := by
    intro n z hz
    obtain ⟨l, rfl⟩ := hgraph hz
    have e : EndBox.val l = 0 ↔ l = 0 := ⟨fun h => EndBox.ext (h.trans (map_zero _).symm),
      fun h => by rw [h, map_zero]⟩
    have e' : EndBox.val (Γ n l) = 0 ↔ Γ n l = 0 := ⟨fun h => EndBox.ext (h.trans
      (map_zero _).symm), fun h => by rw [h, map_zero]⟩
    rw [e, e', map_eq_zero_iff (Γ n) (Γ n).injective]
  obtain ⟨F, hF⟩ := hR.exists_linearEquiv K.δ_pos.ne' K'.δ_pos.ne' h0
    (fun {n y} hy => by
      rw [two_mul] at hy ⊢
      exact ⟨_, hlabel n (EndBox.of y hy)⟩)
    (fun {n y'} hy' => by
      rw [two_mul] at hy' ⊢
      have := hlabel n ((Γ n).symm (EndBox.of y' hy'))
      rw [(Γ n).apply_symm_apply] at this
      exact ⟨_, this⟩)
  refine ⟨fun c => (F c).toLinearMap, ⟨fun {ι X Y} T z => ?_, fun {c} z => ?_⟩,
    fun c => (F c).bijective⟩
  · exact (hF _ _ _).1 (hR.eval (fun i => (hF _ _ _).2 rfl) T.valid (hR.unit _))
  · refine (hF c _ _).1 (adj_mem_valuePairs hx hx' (fun k l => ?_) ((hF c z _).2 rfl))
    have := hlabel k (star l)
    rwa [map_star (Γ k), EndBox.val_star, EndBox.val_star] at this

/-! ### From the operations to the presentations -/

variable {F : ∀ c : Colour, K.gr c.1 (2 * c.2) →ₗ[ℂ] K'.gr c.1 (2 * c.2)}

/-- The pairs of a box and its image under a family of linear maps. -/
def graphPairs (F : ∀ c : Colour, K.gr c.1 (2 * c.2) →ₗ[ℂ] K'.gr c.1 (2 * c.2)) (s : Bool)
    (m : ℕ) : Submodule ℂ (W s × W' s) where
  carrier := {z | z = 0 ∨ ∃ (n : ℕ) (y : K.gr s (2 * n)), 2 * n = m ∧ (y.1, (F (s, n) y).1) = z}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro _ _ (rfl | ⟨n, y, rfl, rfl⟩) (rfl | ⟨n', y', hn', rfl⟩)
    · exact Or.inl (add_zero _)
    · exact Or.inr ⟨n', y', hn', (zero_add _).symm⟩
    · exact Or.inr ⟨n, y, rfl, (add_zero _).symm⟩
    · obtain rfl : n' = n := by omega
      exact Or.inr ⟨n', y + y', rfl, by rw [map_add]; rfl⟩
  smul_mem' := by
    rintro c _ (rfl | ⟨n, y, rfl, rfl⟩)
    · exact Or.inl (smul_zero c)
    · exact Or.inr ⟨n, c • y, rfl, by rw [map_smul]; rfl⟩

/-- The graph of a homomorphism of shaded planar algebras is a correspondence of calculi. -/
theorem isCorrespondence_graphPairs (hF : IsStarHom (operations K) (operations K') F) :
    IsCorrespondence K.toSliceCalculus K'.toSliceCalculus (graphPairs F) := by
  refine ⟨?_, fun s => ?_, ?_, ?_, ?_⟩
  · rintro s m _ (rfl | ⟨n, y, rfl, rfl⟩)
    · exact ⟨zero_mem _, zero_mem _⟩
    · exact ⟨y.2, (F (s, n) y).2⟩
  · exact Or.inr ⟨0, ⟨K.unit s, K.unit_mem s⟩, rfl,
      Prod.ext rfl (congrArg Subtype.val (hF.1 (ShadedPlanar.Picture.empty s) nofun))⟩
  · rintro s p m _ (rfl | ⟨n, y, rfl, rfl⟩) hp
    · exact Or.inl (by rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]; rfl)
    · have h := congrArg Subtype.val (hF.1 (minPicture s p n hp) fun _ => y)
      exact Or.inr ⟨n + 1, _, rfl, Prod.ext (congrArg (K.cup p) (K.ins_unit y.2))
        (h.trans (congrArg (K'.cup p) (K'.ins_unit (F (s, n) y).2)))⟩
  · rintro s p m _ (rfl | ⟨n, y, hn, rfl⟩) hp
    · exact Or.inl (by rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]; rfl)
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain rfl : m = 2 * n := by omega
      have h := congrArg Subtype.val (hF.1 (maxPicture s p n hp) fun _ => y)
      exact Or.inr ⟨n, _, rfl, Prod.ext (congrArg (K.cap p) (K.ins_unit y.2))
        (h.trans (congrArg (K'.cap p) (K'.ins_unit (F (s, n + 1) y).2)))⟩
  · rintro s t p m j _ _ ht (rfl | ⟨i, x, rfl, rfl⟩) (rfl | ⟨n, y, rfl, rfl⟩) hp
    · exact Or.inl (by simp only [Prod.fst_zero, Prod.snd_zero, map_zero]; rfl)
    · exact Or.inl (by simp only [Prod.fst_zero, Prod.snd_zero, map_zero]; rfl)
    · exact Or.inl (by simp only [Prod.fst_zero, Prod.snd_zero, map_zero]; rfl)
    · have h := congrArg Subtype.val (hF.1 (insPicture (j := i) hp
        (ht.trans (sliceShade_eq s p).symm) rfl)
        (pairFamily (P := fun c => K.gr c.1 (2 * c.2)) (c := (t, i)) (d := (s, n)) x y))
      refine Or.inr ⟨n + i, _, Nat.mul_add 2 n i, Prod.ext
        (congrArg (K.ins p x.1) (K.ins_unit y.2))
        (h.trans (congrArg (K'.ins p (F (t, i) x).1) (K'.ins_unit (F (s, n) y).2)))⟩

/-- **An isomorphism of shaded planar algebras is one of presentations.** -/
theorem exists_isPlanarHom_presentation (hF : IsStarHom (operations K) (operations K') F)
    (hbij : ∀ c, Function.Bijective (F c)) :
    ∃ Γ : ∀ k, K.EndBox k ≃⋆ₐ[ℂ] K'.EndBox k,
      K.presentation.IsPlanarHom K'.presentation fun k => (Γ k).toAlgEquiv.toLinearMap := by
  have hR := isCorrespondence_graphPairs hF
  let G : ∀ k, K.EndBox k ≃ₗ[ℂ] K'.EndBox k := fun k =>
    (boxesEquiv K k).symm.trans ((LinearEquiv.ofBijective (F (false, k)) (hbij _)).trans
      (boxesEquiv K' k))
  have hG : ∀ k (y : K.gr false (2 * k)),
      G k (boxesEquiv K k y) = boxesEquiv K' k (F (false, k) y) := fun k y => rfl
  have hpair : ∀ {k : ℕ} {z : W false × W' false} (hz : z ∈ graphPairs F false (k + k)),
      G k (EndBox.of z.1 (hR.mem hz).1) = EndBox.of z.2 (hR.mem hz).2 := by
    rintro k _ (rfl | ⟨n, y, hn, rfl⟩)
    · exact map_zero (G k)
    · obtain rfl : n = k := by omega
      rfl
  have hmul : ∀ k (x y : K.EndBox k), G k (x * y) = G k x * G k y := by
    intro k x y
    obtain ⟨a, rfl⟩ := (boxesEquiv K k).surjective x
    obtain ⟨b, rfl⟩ := (boxesEquiv K k).surjective y
    have h := hF.1 (ShadedPlanar.Picture.mul false k) fun i => bif i then b else a
    rw [← boxesEquiv_mul, hG, hG, hG, ← boxesEquiv_mul]
    refine congrArg (boxesEquiv K' k) (h.trans ?_)
    refine congrArg ((operations K').act (ShadedPlanar.Picture.mul false k)) (funext fun i => ?_)
    cases i <;> rfl
  have hone : ∀ k, G k 1 = 1 := fun k => by
    rw [← boxesEquiv_unit, hG, ← boxesEquiv_unit]
    exact congrArg (boxesEquiv K' k) ((hF.1 (ShadedPlanar.Picture.unit false k) nofun).trans
      (congrArg _ (funext nofun)))
  have hstar : ∀ k (x : K.EndBox k), G k (star x) = star (G k x) := by
    intro k x
    obtain ⟨a, rfl⟩ := (boxesEquiv K k).surjective x
    rw [← boxesEquiv_star, hG, hG, ← boxesEquiv_star]
    exact congrArg (boxesEquiv K' k) (hF.2 (c := (false, k)) a)
  refine ⟨fun k => StarAlgEquiv.ofAlgEquiv (AlgEquiv.ofLinearEquiv (G k) (hone k) (hmul k))
    (hstar k), fun k x => ?_, fun k T => ?_⟩
  · rw [presentation_of, valHom_box]
  · obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
    simp only [presentation_of, valHom_box, TangleB.relabel_ofWord]
    have h := hR.tangleOp (x := fun _ l => EndBox.val l) (x' := fun k l => EndBox.val (G k l))
      (fun k l => Or.inr ⟨k, (boxesEquiv K k).symm l, two_mul k, rfl⟩) (hw.add_right k) (hR.idn k)
    refine (hpair h).trans (EndBox.ext ?_)
    exact (tangleOp_map_relabel K'.toSliceCalculus (fun _ l => EndBox.val l) (fun k l => G k l) _
      _).symm

end FurtherTheorems.PlanarIso
