/-
Subquotients of free sheaves when the torus is turned round.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Subquotient
import Canon.Lemmas.StatementNotions.EquivariantSheaf.Inversion.Pullback

/-!
# Subquotients of free sheaves and turning the torus round

The transport of a subquotient of a free sheaf is given by the corresponding submodules, the basis
vectors having the opposite weights.  Such data correspond after pullbacks, tensor products and
restriction to a closed subscheme if they do before.

## Main definitions and results

* `StatementNotions.EquivariantSheaf.Inversion.Corresponds`
* `StatementNotions.EquivariantSheaf.Inversion.Corresponds.toModuleIso`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram Subquotient

noncomputable section

namespace StatementNotions.EquivariantSheaf.Inversion

variable {P Q ι κ : Type} [Preorder P] [Preorder Q] {X X' : GradedRingDiagram P}
  {Y Y' : GradedRingDiagram Q} (e : Inversion X' X) (f : Inversion Y' Y)

/-- A map of rings on the coordinates. -/
def coordinateMap {R R' : Type} [CommRing R] [CommRing R'] (σ : R' →+* R) (ι : Type) :
    (ι → R') →ₛₗ[σ] (ι → R) where
  toFun v := σ ∘ v
  map_add' _ _ := funext fun _ => map_add σ _ _
  map_smul' _ _ := funext fun _ => map_mul σ _ _

/-- Data on the two diagrams with the same submodules and opposite weights. -/
structure Corresponds (S' : X'.Subquotient ι) (S : X.Subquotient ι) : Prop where
  exp_eq : ∀ i, S'.exp i = -S.exp i
  num_le : ∀ U, S'.num U ≤ (S.num U).comap (coordinateMap (e.app U : X'.ring U →+* X.ring U) ι)
  den_le : ∀ U, S'.den U ≤ (S.den U).comap (coordinateMap (e.app U : X'.ring U →+* X.ring U) ι)
  symm_num_le : ∀ U, S.num U ≤
    (S'.num U).comap (coordinateMap ((e.app U).symm : X.ring U →+* X'.ring U) ι)
  symm_den_le : ∀ U, S.den U ≤
    (S'.den U).comap (coordinateMap ((e.app U).symm : X.ring U →+* X'.ring U) ι)

namespace Corresponds

variable {e f} {S' : X'.Subquotient ι} {S : X.Subquotient ι}

/-- The structure sheaves correspond. -/
theorem unit : e.Corresponds (unit X') (unit X) where
  exp_eq _ := neg_zero.symm
  num_le _ := le_top
  den_le _ := bot_le
  symm_num_le _ := le_top
  symm_den_le _ := bot_le

theorem span_le_comap {R R' : Type} [CommRing R] [CommRing R'] (σ : R' →+* R) {M : Set (ι → R')}
    {N : Set (ι → R)} (h : ∀ v ∈ M, σ ∘ v ∈ N) :
    Submodule.span R' M ≤ (Submodule.span R N).comap (coordinateMap σ ι) :=
  Submodule.span_le.2 fun v hv => Submodule.subset_span (h v hv)

/-- The pullbacks correspond. -/
theorem pullback {T' : Y'.Subquotient ι} {T : Y.Subquotient ι} (h : f.Corresponds T' T)
    (ψ : Map X Y) : e.Corresponds (pullbackSpan (e.conj f ψ) T') (pullbackSpan ψ T) where
  exp_eq := h.exp_eq
  num_le U := span_le_comap _ <| by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, h.num_le _ hv, funext fun i => (e.app_conj f ψ U (v i)).symm⟩
  den_le U := span_le_comap _ <| by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, h.den_le _ hv, funext fun i => (e.app_conj f ψ U (v i)).symm⟩
  symm_num_le U := span_le_comap _ <| by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, h.symm_num_le _ hv, funext fun i => ?_⟩
    exact congrArg (fun a => (e.app U).symm (ψ.app U a)) ((f.app _).apply_symm_apply (v i))
  symm_den_le U := span_le_comap _ <| by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, h.symm_den_le _ hv, funext fun i => ?_⟩
    exact congrArg (fun a => (e.app U).symm (ψ.app U a)) ((f.app _).apply_symm_apply (v i))

/-- The pullbacks along the first projections of products correspond. -/
theorem pullback_fst {T' : X'.Subquotient ι} {T : X.Subquotient ι} (h : e.Corresponds T' T)
    (f : Inversion Y' Y) :
    (e.prod f).Corresponds (Subquotient.pullbackSpan (Map.fst X' Y') T')
      (Subquotient.pullbackSpan (Map.fst X Y) T) :=
  e.conj_fst f ▸ h.pullback (Map.fst X Y)

/-- The pullbacks along the second projections of products correspond. -/
theorem pullback_snd {T' : Y'.Subquotient ι} {T : Y.Subquotient ι} (h : f.Corresponds T' T)
    (e : Inversion X' X) :
    (e.prod f).Corresponds (Subquotient.pullbackSpan (Map.snd X' Y') T')
      (Subquotient.pullbackSpan (Map.snd X Y) T) :=
  e.conj_snd f ▸ h.pullback (Map.snd X Y)

theorem product_le_comap {R R' : Type} [CommRing R] [CommRing R'] (σ : R' →+* R)
    {A' : Submodule R' (ι → R')} {B' : Submodule R' (κ → R')} {A : Submodule R (ι → R)}
    {B : Submodule R (κ → R)} (hA : A' ≤ A.comap (coordinateMap σ ι))
    (hB : B' ≤ B.comap (coordinateMap σ κ)) :
    productSubmodule A' B' ≤ (productSubmodule A B).comap (coordinateMap σ (ι × κ)) :=
  fun _ hu => comp_mem_productSubmodule σ (fun _ hv => hA hv) (fun _ hw => hB hw) hu

theorem sup_le_comap {R R' : Type} [CommRing R] [CommRing R'] (σ : R' →+* R)
    {A' B' : Submodule R' (ι → R')} {A B : Submodule R (ι → R)}
    (hA : A' ≤ A.comap (coordinateMap σ ι)) (hB : B' ≤ B.comap (coordinateMap σ ι)) :
    A' ⊔ B' ≤ (A ⊔ B).comap (coordinateMap σ ι) :=
  sup_le (hA.trans (Submodule.comap_mono le_sup_left))
    (hB.trans (Submodule.comap_mono le_sup_right))

/-- The tensor products correspond. -/
theorem tensor {T' : X'.Subquotient κ} {T : X.Subquotient κ} (h : e.Corresponds S' S)
    (h' : e.Corresponds T' T) : e.Corresponds (S'.tensorSpan T') (S.tensorSpan T) where
  exp_eq p := (congrArg₂ (· + ·) (h.exp_eq p.1) (h'.exp_eq p.2)).trans (neg_add _ _).symm
  num_le U := product_le_comap _ (h.num_le U) (h'.num_le U)
  den_le U := sup_le_comap _ (product_le_comap _ (h.den_le U) (h'.num_le U))
    (product_le_comap _ (h.num_le U) (h'.den_le U))
  symm_num_le U := product_le_comap _ (h.symm_num_le U) (h'.symm_num_le U)
  symm_den_le U := sup_le_comap _ (product_le_comap _ (h.symm_den_le U) (h'.symm_num_le U))
    (product_le_comap _ (h.symm_num_le U) (h'.symm_den_le U))

theorem smul_le_comap {R R' : Type} [CommRing R] [CommRing R'] (σ : R' →+* R) {I' : Ideal R'}
    {I : Ideal R} {A' : Submodule R' (ι → R')} {A : Submodule R (ι → R)}
    (hI : ∀ x ∈ I', σ x ∈ I) (hA : A' ≤ A.comap (coordinateMap σ ι)) :
    I' • A' ≤ (I • A).comap (coordinateMap σ ι) :=
  Submodule.smul_le.2 fun r hr v hv => by
    rw [Submodule.mem_comap, map_smulₛₗ]
    exact Submodule.smul_mem_smul (hI r hr) (hA hv)

/-- The restrictions to corresponding closed subschemes correspond. -/
theorem restrictTo (h : e.Corresponds S' S) {I' : ∀ U, Ideal (X'.ring U)}
    {I : ∀ U, Ideal (X.ring U)} (hI' : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I' U, X'.res h x ∈ I' V)
    (hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, X.res h x ∈ I V)
    (hII : ∀ U x, e.app U x ∈ I U ↔ x ∈ I' U) :
    e.Corresponds (S'.restrictTo I' hI') (S.restrictTo I hI) where
  exp_eq := h.exp_eq
  num_le := h.num_le
  den_le U := sup_le_comap _ (h.den_le U)
    (smul_le_comap _ (fun x hx => (hII U x).2 hx) (h.num_le U))
  symm_num_le := h.symm_num_le
  symm_den_le U := sup_le_comap _ (h.symm_den_le U) (smul_le_comap _
    (fun x hx => (hII U _).1 (((e.app U).apply_symm_apply x).symm ▸ hx)) (h.symm_num_le U))

variable (h : e.Corresponds S' S)

include h

theorem mem_num_iff (U : P) (v : ι → X'.ring U) : e.app U ∘ v ∈ S.num U ↔ v ∈ S'.num U := by
  refine ⟨fun hv => ?_, fun hv => h.num_le U hv⟩
  have h' := h.symm_num_le U hv
  rwa [Submodule.mem_comap, show coordinateMap ((e.app U).symm : X.ring U →+* X'.ring U) ι
    (e.app U ∘ v) = v from funext fun i => (e.app U).symm_apply_apply (v i)] at h'

theorem mem_den_iff (U : P) (v : ι → X'.ring U) : e.app U ∘ v ∈ S.den U ↔ v ∈ S'.den U := by
  refine ⟨fun hv => ?_, fun hv => h.den_le U hv⟩
  have h' := h.symm_den_le U hv
  rwa [Submodule.mem_comap, show coordinateMap ((e.app U).symm : X.ring U →+* X'.ring U) ι
    (e.app U ∘ v) = v from funext fun i => (e.app U).symm_apply_apply (v i)] at h'

omit h in
variable (e ι) in
/-- The isomorphism of the functions applied to the coordinates. -/
def coordinates (U : P) : (ι → X'.ring U) ≃ₗ[ℂ] (ι → X.ring U) :=
  LinearEquiv.piCongrRight fun _ => (e.app U).toLinearEquiv

theorem map_weightPart (A : X'.Site) :
    (S'.weightPart A).map (coordinates ι e A.pos).toLinearMap = S.weightPart (e.site.obj A) := by
  have hw (i : ι) : (e.site.obj A).wt - S.exp i = -(A.wt - S'.exp i) := by
    show -A.wt - S.exp i = _
    rw [h.exp_eq]
    ring
  refine Submodule.ext fun v => ⟨?_, fun hv => ⟨(coordinates ι e A.pos).symm v, ⟨?_, fun i => ?_⟩,
    (coordinates ι e A.pos).apply_symm_apply v⟩⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(h.mem_num_iff A.pos v).2 hv.1, fun i => hw i ▸ e.app_mem_piece (hv.2 i)⟩
  · refine (h.mem_num_iff A.pos _).1 ?_
    rw [show e.app A.pos ∘ (coordinates ι e A.pos).symm v = v from
      (coordinates ι e A.pos).apply_symm_apply v]
    exact hv.1
  · have h := hv.2 i
    rw [hw] at h
    exact neg_neg (A.wt - S'.exp i) ▸ e.symm_mem_piece h

/-- The isomorphism on the coordinates of the sections of one weight. -/
def weightPartEquiv (A : X'.Site) : S'.weightPart A ≃ₗ[ℂ] S.weightPart (e.site.obj A) :=
  (coordinates ι e A.pos).ofSubmodules _ _ (h.map_weightPart A)

theorem map_weightZero (A : X'.Site) :
    (S'.weightZero A).map (h.weightPartEquiv A).toLinearMap = S.weightZero (e.site.obj A) := by
  refine Submodule.ext fun v => ⟨?_, fun hv => ?_⟩
  · rintro ⟨v, hv, rfl⟩
    exact (h.mem_den_iff A.pos v.1).2 hv
  · obtain ⟨v, rfl⟩ := (h.weightPartEquiv A).surjective v
    exact ⟨v, (h.mem_den_iff A.pos v.1).1 hv, rfl⟩

/-- The isomorphism on the sections of one weight. -/
def sectionIso (A : X'.Site) : S'.toModule.obj.obj A ≅ (e.restriction.obj S.toModule).obj.obj A :=
  (Submodule.Quotient.equiv (S'.weightZero A) (S.weightZero (e.site.obj A))
    (h.weightPartEquiv A) (h.map_weightZero A)).toModuleIso

/-- **The transport of a subquotient of a free sheaf.** -/
def toModuleIso : S'.toModule ≅ e.restriction.obj S.toModule :=
  ObjectProperty.isoMk _ (NatIso.ofComponents h.sectionIso fun {A B} g =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => by
      induction x using Submodule.Quotient.induction_on with
      | H v =>
        refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i => ?_))
        show e.app B.pos (Site.compVal A (v.1 i) g.1) =
          Site.compVal (X := X) ⟨A.pos, -A.wt⟩ (B := ⟨A.pos, -A.wt⟩) (D := ⟨B.pos, -B.wt⟩)
            (e.app A.pos (v.1 i)) (e.app B.pos g.1)
        unfold Site.compVal
        split_ifs <;> simp [e.app_res])

end Corresponds

end StatementNotions.EquivariantSheaf.Inversion

end
