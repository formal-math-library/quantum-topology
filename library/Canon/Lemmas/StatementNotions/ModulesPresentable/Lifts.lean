import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.FreeLinear.LeftTensoredEdges
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows
import Canon.Lemmas.InfinityCat.SectionsSmall.Invariance
import Canon.Lemmas.InfinityCat.SectionsSmall.TotalSpace
import Canon.Lemmas.InfinityCat.Stable.PrismClasses
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# Lifts of simplices to a left-tensored infinity-category

Let `r : M ⟶ A` be left tensored over `p` with an underlying infinity-category that has small
fillers.  A simplex of `A` in the fibre over `[m]` has, relative to its boundary, a small set of
classes of lifts to `M` up to homotopy over it, the fibre of `M` over `[m]` being its product
with the underlying infinity-category; a general simplex of `A` is reduced to this case by
pushing along coCartesian edges to the last vertex.  No smallness is asked of `A`.

## Main results

* `InfinityCat.ModulesPresentable.exists_small_lifts_over_fibre`
* `InfinityCat.ModulesPresentable.exists_small_lifts_over_simplex`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.ModulesPresentable

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {n : ℕ}

/-- A homotopy between endomorphisms of a simplex whose ends are identities is constant. -/
theorem homotopy_eq_fst (φ : Δ[n] ⊗ Δ[1] ⟶ (Δ[n] : SSet.{u})) (h₀ : ι₀ ≫ φ = 𝟙 _)
    (h₁ : ι₁ ≫ φ = 𝟙 _) : φ = fst _ _ := by
  refine stdSimplex_hom_ext_vertices fun v => ?_
  obtain ⟨b, t⟩ := v
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
  · exact congrArg (fun ψ => ψ.app _ b) h₀
  · exact congrArg (fun ψ => ψ.app _ b) h₁

/-- Over a simplex of the fibre of `A` over `[m]` the lifts to `M` extending a given lift of the
boundary fall into a small set of classes of homotopy over it relative to the boundary. -/
theorem exists_small_lifts_over_fibre (hr : IsLeftTensored p r)
    (hU : HasSmallFillers.{w} (tensoredUnderlying p r : SSet.{u})) {m : ℕ}
    (γ : Δ[n + 1] ⟶ A) (hγ : γ ≫ p = SSet.const (NDelta.pt fun _ : Fin 1 => ⦋m⦌))
    (a : (∂Δ[n + 1] : SSet.{u}) ⟶ M) :
    ∃ (T : Type u) (_ : Small.{w} T)
      (cls : {f : Δ[n + 1] ⟶ M // ∂Δ[n + 1].ι ≫ f = a ∧ f ≫ r = γ} → T),
      ∀ f f', cls f = cls f' → ∃ H : Δ[n + 1] ⊗ Δ[1] ⟶ M, ι₀ ≫ H = f.1 ∧ ι₁ ≫ H = f'.1 ∧
        (∂Δ[n + 1].ι ▷ Δ[1]) ≫ H = fst _ _ ≫ a ∧ H ≫ r = fst _ _ ≫ γ := by
  by_cases hne : IsEmpty {f : Δ[n + 1] ⟶ M // ∂Δ[n + 1].ι ≫ f = a ∧ f ≫ r = γ}
  · exact ⟨PUnit, inferInstance, fun _ => PUnit.unit, fun f => hne.elim f⟩
  obtain ⟨⟨f₀, hf₀⟩⟩ := not_isEmpty_iff.1 hne
  let B : SSet.{u} := Δ[n + 1]
  let D : B.Subcomplex := ∂Δ[n + 1]
  have hD : ∀ v : B _⦋0⦌, v ∈ D.obj (op ⦋0⦌) := fun v => by simp [B, D, boundary_obj_eq_univ]
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋m⦌
  have := hr.innerFibration
  have := hr.isDeltaMonoidal.isCoCartesianFibration.1
  let rm : (fibre (r ≫ p) s : SSet.{u}) ⟶ fibre p s := fibreMap r rfl s
  have hrm : rm ≫ (fibre p s).ι = (fibre (r ≫ p) s).ι ≫ r := Subcomplex.lift_ι _ _
  let y : B ⟶ fibre p s := Subcomplex.lift γ (range_le_fibre _ _ _ hγ)
  have : InnerFibration rm := innerFibration_fibreMap p r s
  have : InnerFibration (pullback.fst y rm) :=
    Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback y rm).flip inferInstance
  obtain ⟨F, -, hE⟩ := hr.segal m
  have : InnerFibration (show M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from r ≫ p) :=
    hr.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) :=
    quasicategory_fibre (show M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from r ≫ p) _
  have : Quasicategory B := SSet.ChainColimit.quasicategory_stdSimplex (n + 1)
  have hiso := IsEquivalence.pullback_lift (isIsofibration_fibreMap p r hr.isIsofibration s) hE y
  let X : SSet.{u} := pullback y rm
  have : Quasicategory X := hiso.1
  have hB : ∀ d, Small.{w} (B.obj d) := fun d => by
    obtain ⟨⟨k⟩⟩ := d
    exact Countable.toSmall _
  have hXs : HasSmallFillers.{w} X :=
    ((hasSmallFillers_of_small hB).prod hU).of_isEquivalence hiso
  -- lifts of `γ` are sections of `X` over the simplex
  let toM : X ⟶ M := pullback.snd y rm ≫ (fibre (r ≫ p) s).ι
  have htoM : toM ≫ r = pullback.fst y rm ≫ γ := by
    rw [Category.assoc, ← hrm, ← pullback.condition_assoc, Subcomplex.lift_ι]
  let sec : ∀ f : B ⟶ M, f ≫ r = γ → (B ⟶ X) := fun f hf =>
    pullback.lift (𝟙 B) (Subcomplex.lift f (range_le_fibre _ _ _ (by
      rw [← Category.assoc, hf, hγ])))
      (by
        rw [← cancel_mono (fibre p s).ι, Category.id_comp, Category.assoc, hrm,
          Subcomplex.lift_ι_assoc, Subcomplex.lift_ι, hf])
  have hsec : ∀ f hf, sec f hf ≫ toM = f := fun f hf => by
    rw [pullback.lift_snd_assoc, Subcomplex.lift_ι]
  have hsec₁ : ∀ f hf, sec f hf ≫ pullback.fst y rm = 𝟙 B := fun f hf => pullback.lift_fst _ _ _
  have hbd : ∀ f hf, D.ι ≫ f = a → D.ι ≫ sec f hf = D.ι ≫ sec f₀ hf₀.2 := fun f hf ha => by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hsec₁ f hf, hsec₁ f₀ hf₀.2]
    · rw [← cancel_mono (fibre (r ≫ p) s).ι]
      simp only [Category.assoc]
      change D.ι ≫ sec f hf ≫ toM = D.ι ≫ sec f₀ hf₀.2 ≫ toM
      rw [hsec f hf, hsec f₀ hf₀.2]
      exact ha.trans hf₀.1.symm
  obtain ⟨R, hR, -, hcov⟩ := hXs.hasSmallExtensions_of_small hB D hD (D.ι ≫ sec f₀ hf₀.2)
  have key : ∀ f : {f : Δ[n + 1] ⟶ M // ∂Δ[n + 1].ι ≫ f = a ∧ f ≫ r = γ},
      ∃ z : R, RelHomotopic D (sec f.1 f.2.2) z.1 := fun f => by
    obtain ⟨z, hz, h⟩ := hcov _ (hbd f.1 f.2.2 f.2.1)
    exact ⟨⟨z, hz⟩, h⟩
  choose cls hcls using key
  refine ⟨R, hR, cls, fun f f' h => ?_⟩
  obtain ⟨L, L₀, L₁, LA⟩ :=
    (hcls f).trans hD ((show RelHomotopic D (sec f'.1 f'.2.2) (cls f).1 from h ▸ hcls f').symm hD)
  have hfst : L ≫ pullback.fst y rm = fst B Δ[1] := homotopy_eq_fst _
    (by rw [reassoc_of% L₀, hsec₁ _ f.2.2]) (by rw [reassoc_of% L₁, hsec₁ _ f'.2.2])
  refine ⟨L ≫ toM, by rw [reassoc_of% L₀, hsec _ f.2.2],
    by rw [reassoc_of% L₁, hsec _ f'.2.2], ?_, ?_⟩
  · rw [reassoc_of% LA, hsec _ f.2.2]
    exact congrArg (fst _ _ ≫ ·) f.2.1
  · rw [Category.assoc, htoM, reassoc_of% hfst]

/-- Over every simplex of `A` the lifts to `M` extending a given lift of the boundary fall into a
small set of classes of homotopy over it relative to the boundary. -/
theorem exists_small_lifts_over_simplex (hr : IsLeftTensored p r)
    (hU : HasSmallFillers.{w} (tensoredUnderlying p r : SSet.{u}))
    (β : Δ[n + 1] ⟶ A) (a : (∂Δ[n + 1] : SSet.{u}) ⟶ M) (ha : a ≫ r = ∂Δ[n + 1].ι ≫ β) :
    ∃ (T : Type u) (_ : Small.{w} T)
      (cls : {f : Δ[n + 1] ⟶ M // ∂Δ[n + 1].ι ≫ f = a ∧ f ≫ r = β} → T),
      ∀ f f', cls f = cls f' → ∃ H : Δ[n + 1] ⊗ Δ[1] ⟶ M, ι₀ ≫ H = f.1 ∧ ι₁ ≫ H = f'.1 ∧
        (∂Δ[n + 1].ι ▷ Δ[1]) ≫ H = fst _ _ ≫ a ∧ H ≫ r = fst _ _ ≫ β := by
  let B : SSet.{u} := Δ[n + 1]
  let D : B.Subcomplex := ∂Δ[n + 1]
  have hD : ∀ v : B _⦋0⦌, v ∈ D.obj (op ⦋0⦌) := fun v => by simp [B, D, boundary_obj_eq_univ]
  let last : B _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))
  let c : B ⊗ Δ[1] ⟶ B := toLastVertex (n + 1)
  have := hr.innerFibration
  have := hr.quasicategory_base
  have := hr.isCoCartesianFibration.1
  have := hr.isDeltaMonoidal.isCoCartesianFibration.1
  obtain ⟨G, hGp, hG₀, hGco⟩ := hr.isCoCartesianFibration.exists_coCartesian_homotopy a
    ((D.ι ▷ Δ[1]) ≫ c ≫ β ≫ p) (by
      rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_toLastVertex, Category.id_comp,
        reassoc_of% ha])
  -- the homotopy in `A` from `β` into the fibre over the last vertex
  let swapD : Δ[1] ⊗ (D : SSet.{u}) ⟶ (D : SSet.{u}) ⊗ Δ[1] := lift (snd _ _) (fst _ _)
  let swapB : Δ[1] ⊗ B ⟶ B ⊗ Δ[1] := lift (snd _ _) (fst _ _)
  have htrace : ∀ (k : ℕ) (v : B _⦋k + 1⦌),
      SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (Y := (D : SSet.{u}))
        ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op v, hD _⟩) ≫ swapD ≫ G) =
      homotopyTrace G ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op v, hD _⟩ := fun k v => by
    refine congrArg SSet.yonedaEquiv (Eq.trans (Category.assoc _ _ _).symm ?_)
    rw [comp_lift, lift_fst, lift_snd]
  obtain ⟨V, hVG, hV₀, hVp⟩ := exists_lift_homotopy_zero (p := p) D hD (swapD ≫ G ≫ r) β
    (swapB ≫ c ≫ β ≫ p) (by
      rw [← Category.assoc]
      exact (congrArg (· ≫ r) hG₀).trans ha) (by
      rw [Category.assoc, Category.assoc, hGp]
      rfl) (by
      rw [← Category.assoc]
      exact ((congrArg (· ≫ β ≫ p) (ι₀_toLastVertex (n + 1))).trans (Category.id_comp _)).symm)
    fun k v _ _ => by
      have h := ((hr.isCoCartesianEdge_iff _).1
        (cast (congrArg (IsCoCartesianEdge (r ≫ p)) (htrace k v).symm) (hGco _))).2
      rwa [← Category.assoc swapD, ← Category.assoc (lift _ _), SSet.yonedaEquiv_comp]
  let V' : B ⊗ Δ[1] ⟶ A := lift (snd _ _) (fst _ _) ≫ V
  have hV'G : (D.ι ▷ Δ[1]) ≫ V' = G ≫ r := by
    ext d ⟨b, t⟩
    exact congrArg (fun φ : Δ[1] ⊗ (D : SSet.{u}) ⟶ A => φ.app d (t, b)) hVG
  have hV'₀ : ι₀ ≫ V' = β := by
    rw [← hV₀]
    rfl
  have hV'₁ : (ι₁ ≫ V') ≫ p = SSet.const (p.app _ (β.app _ last)) := by
    ext d x
    refine (congrArg (fun φ : Δ[1] ⊗ B ⟶ NDelta.{u} 1 => φ.app d (endSimplex d 1, x)) hVp).trans ?_
    exact congrArg (fun φ : B ⟶ NDelta.{u} 1 => φ.app d x)
      (show ι₁ ≫ c ≫ β ≫ p = SSet.const (p.app _ (β.app _ last)) by
        rw [← Category.assoc, ι₁_toLastVertex, ← Category.assoc, const_comp, const_comp])
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p.app _ (β.app _ last) = NDelta.pt fun _ => ⦋m⦌ :=
    ⟨((nerveEquiv (p.app _ (β.app _ last))).unop.shape 0).len,
      (nerveEquiv.symm_apply_apply _).symm.trans (congrArg (fun I => NDelta.pt.{u} I)
        (funext fun j => by rw [Subsingleton.elim j 0]; rfl))⟩
  obtain ⟨T, hT, cls, hcls⟩ := exists_small_lifts_over_fibre hr hU (ι₁ ≫ V')
    (hV'₁.trans (congrArg SSet.const hm)) (ι₁ ≫ G)
  -- pushing a lift along the homotopy
  have hpush : ∀ f : {f : Δ[n + 1] ⟶ M // ∂Δ[n + 1].ι ≫ f = a ∧ f ≫ r = β},
      ∃ K : B ⊗ Δ[1] ⟶ M, (D.ι ▷ Δ[1]) ≫ K = G ∧ ι₀ ≫ K = f.1 ∧ K ≫ r = V' := by
    intro f
    obtain ⟨l, hlG, hl₀, hlr⟩ := exists_lift_homotopy_zero (p := r) D hD (swapD ≫ G) f.1 V (by
        rw [← Category.assoc]
        exact hG₀.trans f.2.1.symm) (by rw [Category.assoc]; exact hVG.symm) (by
        rw [hV₀]
        exact f.2.2)
      fun k v _ _ => ((hr.isCoCartesianEdge_iff _).1
        (cast (congrArg (IsCoCartesianEdge (r ≫ p)) (htrace k v).symm) (hGco _))).1
    refine ⟨lift (snd _ _) (fst _ _) ≫ l, ?_, ?_, ?_⟩
    · ext d ⟨b, t⟩
      exact congrArg (fun φ : Δ[1] ⊗ (D : SSet.{u}) ⟶ M => φ.app d (t, b)) hlG
    · rw [← hl₀]
      rfl
    · rw [Category.assoc, hlr]
  choose K hKG hK₀ hKr using hpush
  let push : {f : Δ[n + 1] ⟶ M // ∂Δ[n + 1].ι ≫ f = a ∧ f ≫ r = β} →
      {g : Δ[n + 1] ⟶ M // ∂Δ[n + 1].ι ≫ g = ι₁ ≫ G ∧ g ≫ r = ι₁ ≫ V'} := fun f =>
    ⟨ι₁ ≫ K f, by rw [← hKG f]; exact (ι₁_comp_assoc _ _).symm, by rw [Category.assoc, hKr]⟩
  refine ⟨T, hT, fun f => cls (push f), fun f f' h => ?_⟩
  obtain ⟨H, H₀, H₁, HA, Hr⟩ := hcls _ _ h
  -- the homotopy between the ends is carried back along the two pushes
  let U : (B ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    D.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hU₀ : ∀ z : (B ⊗ Δ[1] : SSet.{u}) _⦋0⦌, z ∈ U.obj (op ⦋0⦌) := fun z =>
    (Subcomplex.mem_unionProd_iff _ _ z).2 (Or.inr (hD z.1))
  obtain ⟨W, hW₀, hW₁, hWA⟩ := exists_square_boundary D ((fst _ _ ▷ Δ[1]) ≫ G) (K f) (K f')
    (by rw [← comp_whiskerRight_assoc, ι₀_fst, id_whiskerRight, Category.id_comp, hKG])
    (by rw [← comp_whiskerRight_assoc, ι₁_fst, id_whiskerRight, Category.id_comp, hKG])
  have hend : ∀ d (b : B.obj d) (i : Fin 2),
      ((b, endSimplex d i) : (B ⊗ Δ[1] : SSet.{u}).obj d) ∈ U.obj d := fun d b i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have hWr : ∀ d (b : B.obj d) (t s : (Δ[1] : SSet.{u}).obj d) (hbt : (b, t) ∈ U.obj d),
      r.app d (W.app d (⟨(b, t), hbt⟩, s)) = V'.app d (b, s) := fun d b t s hbt => by
    rcases (Subcomplex.mem_unionProd_iff _ _ (b, t)).1 hbt with ht | hb
    · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · exact (congrArg (r.app d) (hW₀ d _ rfl)).trans
          (congrArg (fun φ : B ⊗ Δ[1] ⟶ A => φ.app d (b, s)) (hKr f))
      · exact (congrArg (r.app d) (hW₁ d _ rfl)).trans
          (congrArg (fun φ : B ⊗ Δ[1] ⟶ A => φ.app d (b, s)) (hKr f'))
    · exact (congrArg (r.app d) (hWA d _ hb)).trans
        (congrArg (fun φ : (D : SSet.{u}) ⊗ Δ[1] ⟶ A => φ.app d (⟨b, hb⟩, s)) hV'G).symm
  obtain ⟨L, hLW, -, hLr⟩ := exists_lift_homotopy_one (p := r) U hU₀
    (lift (snd _ _) (fst _ _) ≫ W) H
    (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ V') (by
      ext d ⟨⟨b, t⟩, hbt⟩
      rcases (Subcomplex.mem_unionProd_iff _ _ (b, t)).1 hbt with ht | hb
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · exact (hW₀ d _ rfl).trans (congrArg (fun φ : B ⟶ M => φ.app d b) H₀).symm
        · exact (hW₁ d _ rfl).trans (congrArg (fun φ : B ⟶ M => φ.app d b) H₁).symm
      · exact (hWA d _ hb).trans
          (congrArg (fun φ : (D : SSet.{u}) ⊗ Δ[1] ⟶ M => φ.app d (⟨b, hb⟩, t)) HA).symm) (by
      ext d ⟨s, ⟨⟨b, t⟩, hbt⟩⟩
      exact hWr d b t s hbt) (by
      ext d ⟨b, t⟩
      exact congrArg (fun φ : B ⊗ Δ[1] ⟶ A => φ.app d (b, t)) Hr) fun k z _ hz => by
      obtain ⟨-, -, hv⟩ := prod_vertices hz
      have hlast : B.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1))).op z.1 = last := by
        have hz₁ : z.1 ∉ D.obj (op ⦋k + 1⦌) := fun hb =>
          hz ((Subcomplex.mem_unionProd_iff _ _ z).2 (Or.inr hb))
        obtain ⟨i, hi⟩ := not_not.1 hz₁ (Fin.last (n + 1))
        refine SSet.stdSimplex.ext _ _ fun _ => le_antisymm (Fin.le_last _) ?_
        change Fin.last (n + 1) ≤ stdSimplex.asOrderHom z.1 (Fin.last (k + 1))
        exact hi ▸ (stdSimplex.asOrderHom z.1).monotone (Fin.le_last i)
      have hG' : Nonempty (Edge.mk' (homotopyTrace G ⟨last, hD _⟩)).InvStruct := by
        refine IsCoCartesianEdge.invStruct_of_degenerate (p := r ≫ p) (hGco _)
          (s := p.app _ (β.app _ last)) ?_
        have hc : c.app (op ⦋1⦌) ((lift (SSet.const last) (𝟙 Δ[1])).app _
            (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) = B.σ 0 last :=
          SSet.stdSimplex.ext _ _ fun l => (ite_self _ :
            (if stdSimplex.asOrderHom (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) l = 0
              then Fin.last (n + 1) else Fin.last (n + 1)) = Fin.last (n + 1))
        refine (congrArg (fun φ : (D : SSet.{u}) ⊗ Δ[1] ⟶ NDelta.{u} 1 => φ.app _
          ((lift (SSet.const (⟨last, hD _⟩ : (D : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1])).app _
            (SSet.yonedaEquiv (𝟙 Δ[1])))) hGp).trans ?_
        refine (congrArg ((β ≫ p).app _) hc).trans ?_
        exact NatTrans.naturality_apply (β ≫ p) _ _
      obtain ⟨I⟩ := hG'
      refine ⟨I.ofEq ?_⟩
      rw [← Category.assoc, comp_lift, lift_fst, lift_snd]
      refine Eq.trans ?_
        (homotopyTrace_glue D W (K f') 1 hW₁ ⟨_, hU₀ _⟩ (congrArg Prod.snd hv)).symm
      change _ = homotopyTrace (K f')
        (B.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1))).op z.1)
      rw [hlast]
      exact (congrArg (homotopyTrace · _) (hKG f')).symm.trans (homotopyTrace_whiskerRight _ _ _)
  refine ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ L, ?_, ?_, ?_, ?_⟩
  · ext d b
    exact (congrArg (fun φ : Δ[1] ⊗ (U : SSet.{u}) ⟶ M =>
      φ.app d (endSimplex d 0, ⟨(b, endSimplex d 0), hend d b 0⟩)) hLW).trans
      ((hW₀ d _ rfl).trans (congrArg (fun φ : B ⟶ M => φ.app d b) (hK₀ f)))
  · ext d b
    exact (congrArg (fun φ : Δ[1] ⊗ (U : SSet.{u}) ⟶ M =>
      φ.app d (endSimplex d 0, ⟨(b, endSimplex d 1), hend d b 1⟩)) hLW).trans
      ((hW₁ d _ rfl).trans (congrArg (fun φ : B ⟶ M => φ.app d b) (hK₀ f')))
  · ext d ⟨⟨b, hb⟩, t⟩
    exact (congrArg (fun φ : Δ[1] ⊗ (U : SSet.{u}) ⟶ M =>
      φ.app d (endSimplex d 0, ⟨(b, t), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hb)⟩))
      hLW).trans ((hWA d _ hb).trans
        (congrArg (fun φ : (D : SSet.{u}) ⟶ M => φ.app d ⟨b, hb⟩) hG₀))
  · ext d ⟨b, t⟩
    exact (congrArg (fun φ : Δ[1] ⊗ (B ⊗ Δ[1]) ⟶ A => φ.app d (endSimplex d 0, (b, t))) hLr).trans
      (congrArg (fun φ : B ⟶ A => φ.app d b) hV'₀)

end InfinityCat.ModulesPresentable
