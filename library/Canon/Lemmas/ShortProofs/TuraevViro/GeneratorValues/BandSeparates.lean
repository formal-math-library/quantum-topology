/-
The functionals of a band with one cell separate the states.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandFunctional
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwoCellNondegenerate
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The functionals of a band with one cell separate the states

When the band is one 2-cell and every edge lies on its rim, a labelling is given by the colours of
the rim and the sphere value pairs the vertex of the cell with the vertex of the root cell without
kernel.  So a state on which the functionals of all root vertices and all functionals of the disc
vertices vanish is zero.

## Main results

* `IsBandIn.eq_zero_of_bandFunctional_eq_zero`: the functionals separate the states.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (discHollow discWord_of_eq_none eqToHom_congr_family)
open scoped TensorProduct

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F Rm : Type t} [Finite D] [Finite Rm] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}} {A : Set F} {Γ : Set E}
  {j : Rm → D} {ν : Equiv.Perm Rm}

omit [Finite Rm] in
open Classical in
/-- **On a cycle on the sphere every functional of one vertex is the pairing with a vertex of the
other 2-cell.** -/
theorem exists_sphereValue_mk_eq
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {baseF : F → D} (hbase : ∀ f, M.face (baseF f) = f) (d : D)
    (hconn : ∀ d', M.component d' = M.component d)
    (hχ : M.componentEulerChar (M.component d) = 2) {i₀ i₁ : F} (hne : i₀ ≠ i₁)
    (htwo : ∀ f, f = i₀ ∨ f = i₁) (hside : ∀ y, M.face y ≠ M.face (M.flip y))
    (hs : HasSphereValue k C M o baseF) (X : E → C)
    (φ : (𝟙_ C ⟶ boundaryWord M o baseF X i₀) →ₗ[k] k) :
    ∃ u : 𝟙_ C ⟶ boundaryWord M o baseF X i₁,
      ∀ ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o baseF X f, ψ i₁ = u →
        sphereValue hs (extendedMk k M o baseF (fun _ => none) X ψ) = φ (ψ i₀) := by
  have : ∀ W W' : C, FiniteDimensional k (W ⟶ W') := fun W W' =>
    IsLocallyFinite.finite_hom (k := k) W W'
  let upd : (𝟙_ C ⟶ boundaryWord M o baseF X i₀) → (𝟙_ C ⟶ boundaryWord M o baseF X i₁) →
      ∀ f, 𝟙_ C ⟶ boundaryWord M o baseF X f :=
    fun x y => Function.update (Function.update 0 i₀ x) i₁ y
  have h₀ : ∀ x y, upd x y i₀ = x := fun x y =>
    (Function.update_of_ne hne _ _).trans (Function.update_self _ _ _)
  have h₁ : ∀ x y, upd x y i₁ = y := fun x y => Function.update_self _ _ _
  let P : (𝟙_ C ⟶ boundaryWord M o baseF X i₀) → (𝟙_ C ⟶ boundaryWord M o baseF X i₁) → k :=
    fun x y => sphereValue hs (extendedMk k M o baseF (fun _ => none) X (upd x y))
  let B : (𝟙_ C ⟶ boundaryWord M o baseF X i₀) →ₗ[k]
      (𝟙_ C ⟶ boundaryWord M o baseF X i₁) →ₗ[k] k := LinearMap.mk₂ k P
    (fun x x' y => (congrArg (sphereValue hs) (extendedMk_add (Y := fun _ => none) i₀
        (ψ₁ := upd x y) (ψ₂ := upd x' y)
        (fun f hf => by
          obtain rfl := (htwo f).resolve_left hf
          exact ⟨(h₁ _ _).trans (h₁ _ _).symm, (h₁ _ _).trans (h₁ _ _).symm⟩)
        ((h₀ _ _).trans (congrArg₂ (· + ·) (h₀ x y).symm (h₀ x' y).symm)))).trans
      (map_add _ _ _))
    (fun c x y => (congrArg (sphereValue hs) (extendedMk_smul (Y := fun _ => none) i₀ c
        (ψ₁ := upd x y)
        (fun f hf => by
          obtain rfl := (htwo f).resolve_left hf
          exact (h₁ _ _).trans (h₁ _ _).symm)
        ((h₀ _ _).trans (congrArg (c • ·) (h₀ x y).symm)))).trans
      (map_smul _ _ _))
    (fun x y y' => (congrArg (sphereValue hs) (extendedMk_add (Y := fun _ => none) i₁
        (ψ₁ := upd x y) (ψ₂ := upd x y')
        (fun f hf => by
          obtain rfl := (htwo f).resolve_right hf
          exact ⟨(h₀ _ _).trans (h₀ _ _).symm, (h₀ _ _).trans (h₀ _ _).symm⟩)
        ((h₁ _ _).trans (congrArg₂ (· + ·) (h₁ x y).symm (h₁ x y').symm)))).trans
      (map_add _ _ _))
    (fun c x y => (congrArg (sphereValue hs) (extendedMk_smul (Y := fun _ => none) i₁ c
        (ψ₁ := upd x y)
        (fun f hf => by
          obtain rfl := (htwo f).resolve_right hf
          exact (h₀ _ _).trans (h₀ _ _).symm)
        ((h₁ _ _).trans (congrArg (c • ·) (h₁ x y).symm)))).trans (map_smul _ _ _))
  have hP : ∀ ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o baseF X f,
      sphereValue hs (extendedMk k M o baseF (fun _ => none) X ψ) = B (ψ i₀) (ψ i₁) := fun ψ =>
    congrArg (sphereValue hs) (congrArg _ (funext fun f => by
      rcases htwo f with rfl | rfl
      · exact (h₀ _ _).symm
      · exact (h₁ _ _).symm))
  have hB : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine eq_zero_of_sphereValue_mk_eq_zero hdim hbase d hconn hχ hne htwo hside hs X
      fun ψ hψ => ?_
    rw [hP ψ, hψ, hx, LinearMap.zero_apply]
  obtain ⟨u, hu⟩ := ((LinearMap.dualMap_surjective_of_injective hB).comp
    (Module.bijective_dual_eval k (𝟙_ C ⟶ boundaryWord M o baseF X i₁)).2) φ
  refine ⟨u, fun ψ hψ => ?_⟩
  rw [hP ψ, hψ]
  exact LinearMap.congr_fun hu (ψ i₀)

/-- **Every functional of the vertex of a single cell is the pairing with a root vertex.** -/
theorem IsCutRim.exists_cutScalar_eq (h : IsCutRim M A Γ j ν)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hs : h.IsCutSphere k C o base) {f₀ : F} (hf₀ : f₀ ∈ A) (hone : ∀ f ∈ A, f = f₀)
    (hall : ∀ e, e ∈ Γ) (hroot : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid ν), q = q')
    (q₀ : Quotient (Equiv.Perm.SameCycle.setoid ν)) (d : CutDart M A Rm)
    (hconn : ∀ d', h.cutMap.component d' = h.cutMap.component d)
    (hχ : h.cutMap.componentEulerChar (h.cutMap.component d) = 2) (X : E → C)
    (φ : (𝟙_ C ⟶ boundaryWord M o base.1 X f₀) →ₗ[k] k) :
    ∃ g : ∀ q, 𝟙_ C ⟶ h.rootWord o base X q,
      ∀ χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f,
        h.cutScalar o base hs X χ g = φ (χ f₀) := by
  have htwo : ∀ f, f = Sum.inl (⟨f₀, hf₀⟩ : {f : F // f ∈ A}) ∨ f = Sum.inr q₀ := by
    rintro (⟨f, hf⟩ | q)
    · exact Or.inl (congrArg Sum.inl (Subtype.ext (hone f hf)))
    · exact Or.inr (congrArg Sum.inr (hroot q q₀))
  have hside : ∀ y, h.cutMap.face y ≠ h.cutMap.face (h.cutMap.flip y) := by
    rintro (y | b)
    · obtain ⟨b, hb⟩ := h.mem_range.2 ⟨y.2, hall _⟩
      show _ ≠ Sum.map _ _ (h.cutFlip (.inl y))
      rw [h.cutFlip_inl_rim hb]
      exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
  obtain ⟨u, hu⟩ := exists_sphereValue_mk_eq hdim (h.cutBase base).2 d hconn hχ Sum.inl_ne_inr htwo
    hside hs (fun e => X (h.cutEdge e))
    (φ ∘ₗ Linear.rightComp k (𝟙_ C) (eqToHom (h.boundaryWord_cutMap o base X ⟨f₀, hf₀⟩)))
  refine ⟨fun q => u ≫ eqToHom (congrArg (h.rootWord o base X) (hroot q₀ q)), fun χ => ?_⟩
  refine (hu _ ?_).trans ?_
  · show u ≫ eqToHom _ = u
    rw [eqToHom_refl, Category.comp_id]
  · simp only [LinearMap.comp_apply, Linear.rightComp_apply, IsCutRim.cutVertices, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]

variable {ι : Type*} [Fintype ι] {S : BandShape C Rm ι} {Y : F → Option (Center C)}
  {disc : ι → F}

open Classical in
/-- **The functionals of a band with one cell and all edges on its rim separate the states.** -/
theorem IsBandIn.eq_zero_of_bandFunctional_eq_zero
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (h : IsBandIn S M o base Y Γ j disc) (hs : h.cutRim.IsCutSphere k C o base)
    {f₀ : F} (hf₀ : Y f₀ = none) (hone : ∀ f, Y f = none → f = f₀)
    (hcover : ∀ e, ∃ b, M.edge (j b) = e)
    (hroot : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q')
    (q₀ : Quotient (Equiv.Perm.SameCycle.setoid S.next))
    (d : CutDart M {f | Y f = none} Rm)
    (hconn : ∀ d', h.cutRim.cutMap.component d' = h.cutRim.cutMap.component d)
    (hχ : h.cutRim.cutMap.componentEulerChar (h.cutRim.cutMap.component d) = 2)
    (r : SimpleClass C → k) {w : k} (hw : w ≠ 0) {x : extendedStateSpace k C M o base Y}
    (hx : ∀ g θ, h.bandFunctional hs g θ r w x = 0) : x = 0 := by
  have : ∀ W W' : C, FiniteDimensional k (W ⟶ W') := fun W W' =>
    IsLocallyFinite.finite_hom (k := k) W W'
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have := Fintype.ofFinite F
  have hall : ∀ e, e ∈ Γ := fun e => by
    obtain ⟨b, rfl⟩ := hcover e
    exact h.cutRim.edge_rim b
  have hweight : ∀ l : E → SimpleClass C, bandWeight Γ j M r w l ≠ 0 := fun l => by
    rw [bandWeight, show Γᶜ = ∅ from Set.compl_empty_iff.2 (Set.eq_univ_of_forall hall),
      finprod_mem_empty, one_mul]
    exact pow_ne_zero _ hw
  refine DFinsupp.ext fun l => ?_
  let lam : Rm → C := rimColour M j fun e => (l e).out
  let b := fun f => Module.finBasis k
    (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))
  refine (Basis.piTensorProduct b).ext_elem fun p => ?_
  show _ = (Basis.piTensorProduct b).repr 0 p
  rw [map_zero, Finsupp.zero_apply]
  obtain ⟨g₀, hg₀⟩ := h.cutRim.exists_cutScalar_eq hdim hs hf₀ (fun f hf => hone f hf) hall hroot
    q₀ d hconn hχ (fun e => (l e).out)
    (((b f₀).coord (p f₀)).comp
      (Linear.rightComp k (𝟙_ C) (eqToHom (discWord_of_eq_none hf₀ _).symm)))
  let g : ∀ lam' q, 𝟙_ C ⟶ S.rootObj lam' q := fun lam' q =>
    if e : lam' = lam then g₀ q ≫ eqToHom (by rw [e]; exact (h.rootObj_eq _ q).symm) else 0
  let θ : ∀ lam' i, (𝟙_ C ⟶ S.discObj lam' i) →ₗ[k] k := fun lam' i =>
    if e : lam' = lam then
      ((b (disc i)).coord (p (disc i))).comp
        (Linear.rightComp k (𝟙_ C) (eqToHom (by rw [e]; exact (h.discObj_eq _ i).symm)))
    else 0
  let Φ : extendedStateSpace k C M o base Y →ₗ[k] k := bandWeight Γ j M r w l •
    (((Basis.piTensorProduct b).coord p).comp (DirectSum.component k (E → SimpleClass C)
      (fun l => (extendedLabelledStateSpace k M o base Y fun e => (l e).out : Type _)) l))
  suffices key : h.bandFunctional hs g θ r w = Φ by
    have := (LinearMap.congr_fun key x).symm.trans (hx g θ)
    exact (mul_eq_zero.1 this).resolve_left (hweight l)
  refine discLabelIncl_hom_ext k M o base Y fun l' y => ?_
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c ψ =>
    simp only [map_smul]
    refine congrArg (c • ·) ?_
    rw [h.bandFunctional_tprod]
    rcases eq_or_ne l' l with rfl | hne
    · refine congrArg (bandWeight Γ j M r w l' * ·) ?_
      have hself : DirectSum.component k (E → SimpleClass C)
          (fun l => (extendedLabelledStateSpace k M o base Y fun e => (l e).out : Type _)) l'
          (discLabelIncl k M o base Y l' (PiTensorProduct.tprod k ψ)) = PiTensorProduct.tprod k ψ :=
        DirectSum.component.lof_self k _ _
      refine Eq.trans ?_ (congrArg ((Basis.piTensorProduct b).coord p) hself).symm
      refine Eq.trans ?_ (Basis.piTensorProduct_repr_tprod_apply b ψ p).symm
      have hsplit : (Finset.univ : Finset F) = insert f₀ (Finset.univ.image disc) := by
        refine (Finset.eq_univ_iff_forall.2 fun f => ?_).symm
        by_cases hf : Y f = none
        · exact Finset.mem_insert.2 (Or.inl (hone f hf))
        · obtain ⟨i, hi⟩ := h.exists_disc f hf
          exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)
      have hnot : f₀ ∉ (Finset.univ : Finset ι).image disc := fun hm => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm
        rw [h.colour_eq i] at hf₀
        exact Option.some_ne_none _ hf₀
      rw [hsplit, Finset.prod_insert hnot, Finset.prod_image fun i _ i' _ e => h.disc_injective e]
      refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ => ?_)
      · have hg : (fun q => g lam q ≫ eqToHom (h.rootObj_eq _ q)) = g₀ := funext fun q => by
          simp only [g, dite_true, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        rw [hg, hg₀]
        simp only [discHollow, dif_pos hf₀, LinearMap.comp_apply, Linear.rightComp_apply,
          Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Module.Basis.coord_apply]
      · show θ lam i _ = _
        simp only [θ, dite_true, LinearMap.comp_apply, Linear.rightComp_apply, Category.assoc,
          eqToHom_trans, eqToHom_refl, Category.comp_id, Module.Basis.coord_apply]
    · have hlam : rimColour M j (fun e => (l' e).out) ≠ lam := fun e => hne (funext fun e' => by
        obtain ⟨b', rfl⟩ := hcover e'
        have h' := congrFun e b'
        simp only [lam, rimColour, M.edge_flip_eq] at h'
        exact Quotient.out_injective (Subtype.ext h'))
      have hz : h.cutRim.cutScalar o base hs (fun e => (l' e).out) (discHollow Y ψ)
          (fun q => g (rimColour M j fun e => (l' e).out) q ≫ eqToHom (h.rootObj_eq _ q)) = 0 :=
        (congrArg (sphereValue hs) (extendedMk_eq_zero (Sum.inr q₀)
          (by simp [IsCutRim.cutVertices, g, dif_neg hlam]; rfl))).trans (map_zero _)
      rw [hz, zero_mul, mul_zero]
      have hother : DirectSum.component k (E → SimpleClass C)
          (fun l => (extendedLabelledStateSpace k M o base Y fun e => (l e).out : Type _)) l
          (discLabelIncl k M o base Y l' (PiTensorProduct.tprod k ψ)) = 0 :=
        (DirectSum.component.of k l l' _).trans (dif_neg hne)
      exact ((congrArg (bandWeight Γ j M r w l * ·)
        ((congrArg ((Basis.piTensorProduct b).coord p) hother).trans (map_zero _))).trans
          (mul_zero _)).symm
  | add x y hx hy => simp only [map_add, hx, hy]

end ShortProofs.TuraevViroExtended
