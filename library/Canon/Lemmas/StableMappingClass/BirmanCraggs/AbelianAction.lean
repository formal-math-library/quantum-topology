/-
The action of an extension by the identity on abelian quotients of the fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.StableMappingClass.BirmanCraggs.ExtendByIdentity
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.CollarRestriction
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Extensions by the identity act trivially on abelian quotients

Let a compact connected surface with connected boundary be embedded in a surface without
boundary.  A homeomorphism of the small surface which fixes the boundary and acts trivially on
the abelian quotients of its fundamental group extends by the identity to a map which acts
trivially on the abelian quotients of the fundamental group of the large one.

The difference of the two values of a homomorphism is a multiplicative function on paths.  A
collar pushes a neighbourhood of the outside onto the outside, where the function is `1`; so
after a change of gauge it is `1` on the paths inside either set of an open cover.

## Main results

* `StableMappingClass.BirmanCraggs.hom_mapOfEq_eq`.
-/

noncomputable section

open Set Topology MulOpposite
open scoped unitInterval

namespace StableMappingClass.BirmanCraggs

/-- A homeomorphism of an embedded surface which fixes the connected boundary and preserves every
homomorphism of the fundamental group to a commutative group extends to a map with the same
property. -/
theorem hom_mapOfEq_eq {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] [T2Space X]
    [CompactSpace S] [PathConnectedSpace S] [PathConnectedSpace X]
    (hS : TopManifold.IsTopologicalManifold 2 S)
    (hB : IsPathConnected (TopManifold.boundary 2 S))
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), x ∈ φ.source)
    {e : S → X} (he : IsEmbedding e) (f : S ≃ₜ S)
    (hfix : ∀ s ∈ TopManifold.boundary 2 S, f s = s) {s₀ : S}
    (hs₀ : s₀ ∈ TopManifold.boundary 2 S) {A : Type*} [CommGroup A]
    (hhom : ∀ (χ : FundamentalGroup S s₀ →* A) (γ : FundamentalGroup S s₀),
      χ (FundamentalGroup.mapOfEq (f : C(S, S)) (hfix s₀ hs₀) γ) = χ γ)
    (ψ : C(X, X)) (hψ : ⇑ψ = extendFun e f) (hψ₀ : ψ (e s₀) = e s₀)
    (χ : FundamentalGroup X (e s₀) →* A) (γ : FundamentalGroup X (e s₀)) :
    χ (FundamentalGroup.mapOfEq ψ hψ₀ γ) = χ γ := by
  classical
  set B : Set S := TopManifold.boundary 2 S with hBdef
  have hψe : ∀ s, ψ (e s) = e (f s) := fun s => by rw [hψ, extendFun_apply he.injective]
  have hopen : IsOpen (e '' Bᶜ) := isOpen_image_compl_boundary hS hX he
  -- the outside, fixed by the map
  let C : Set X := (e '' Bᶜ)ᶜ
  have hψC : ∀ x ∈ C, ψ x = x := by
    intro x hx
    by_cases hr : x ∈ range e
    · obtain ⟨s, rfl⟩ := hr
      rw [hψe, hfix s (by_contra fun hs => hx ⟨s, hs, rfl⟩)]
    · rw [hψ, extendFun_of_notMem _ hr]
  -- the difference of the two values, as a function of paths
  let η : ∀ x : X, Path (e s₀) x := fun x =>
    if hx : x = e s₀ then (Path.refl _).cast rfl hx else PathConnectedSpace.somePath _ x
  have hη : η (e s₀) = Path.refl (e s₀) := by simp [η]
  let D : ∀ a b : X, Path a b → Aᵐᵒᵖ := fun a b p =>
    VanKampen.homFun η χ _ _ (p.map ψ.continuous) * (VanKampen.homFun η χ _ _ p)⁻¹
  have hDmul : ∀ {a b c : X} (p : Path a b) (q : Path b c),
      D _ _ (p.trans q) = D _ _ p * D _ _ q := by
    intro a b c p q
    simp only [D, Path.map_trans, VanKampen.homFun_trans, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  have hDhom : ∀ {a b : X} (p q : Path a b), p.Homotopic q → D _ _ p = D _ _ q := by
    intro a b p q h
    simp only [D, VanKampen.homFun_eq_of_homotopic η χ _ _ h,
      VanKampen.homFun_eq_of_homotopic η χ _ _ (h.map ψ)]
  have hDC : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ C) → D _ _ p = 1 := by
    intro a b p hp
    have h := VanKampen.congr_of_forall_eq (VanKampen.homFun η χ) (p.map ψ.continuous) p
      fun t => hψC _ (hp t)
    simp only [D, h, mul_inv_cancel]
  -- it is trivial on loops of the small surface
  have hDloop : ∀ q : Path s₀ s₀, D _ _ (q.map he.continuous) = 1 := by
    intro q
    have h := hhom (χ.comp (FundamentalGroup.map (⟨e, he.continuous⟩ : C(S, X)) s₀))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
    simp only [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply] at h
    have h1 : VanKampen.homFun η χ _ _ ((q.map he.continuous).map ψ.continuous) =
        VanKampen.homFun η χ _ _ (q.map he.continuous) := by
      rw [VanKampen.congr_of_forall_eq (VanKampen.homFun η χ)
        ((q.map he.continuous).map ψ.continuous)
        (((q.map f.continuous).cast (hfix s₀ hs₀).symm (hfix s₀ hs₀).symm).map he.continuous)
        (fun t => hψe (q t)), VanKampen.homFun_loop hη, VanKampen.homFun_loop hη]
      exact congrArg op h
    simp only [D, h1, mul_inv_cancel]
  -- so on two paths of the small surface to the base point it takes one value
  have hDeq : ∀ {s : S} (q q' : Path s s₀),
      D _ _ (q.map he.continuous) = D _ _ (q'.map he.continuous) := by
    intro s q q'
    have h1 : (q.map he.continuous).Homotopic
        ((q'.map he.continuous).trans ((q'.symm.trans q).map he.continuous)) := by
      have h2 : q.Homotopic (q'.trans (q'.symm.trans q)) := by
        rw [← Path.Homotopic.Quotient.eq]
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.refl_trans]
      have h3 := h2.map ⟨e, he.continuous⟩
      simpa only [Path.map_trans] using h3
    rw [hDhom _ _ h1, hDmul, hDloop, mul_one]
  -- the gauge
  let c : X → Aᵐᵒᵖ := fun x => if hx : x ∈ range e then
    D _ _ ((PathConnectedSpace.somePath hx.choose s₀).map he.continuous) else 1
  have hc : ∀ {s : S} (q : Path s s₀), c (e s) = D _ _ (q.map he.continuous) := by
    intro s q
    have hx : e s ∈ range e := mem_range_self s
    simp only [c, dif_pos hx]
    have hs : s = hx.choose := he.injective hx.choose_spec.symm
    rw [hDeq _ (q.cast hs.symm rfl)]
    exact VanKampen.congr_of_forall_eq D _ _ fun t => rfl
  have hcC : ∀ x ∈ C, c x = 1 := by
    intro x hx
    by_cases hr : x ∈ range e
    · obtain ⟨s, rfl⟩ := hr
      have hs : s ∈ B := by_contra fun hs => hx ⟨s, hs, rfl⟩
      let q := (hB.joinedIn s hs s₀ hs₀).somePath
      rw [hc q, hDC]
      exact fun t => fun ⟨s', hs', h⟩ =>
        hs' (he.injective h ▸ (hB.joinedIn s hs s₀ hs₀).somePath_mem t)
    · exact dif_neg hr
  -- the push along the collar
  obtain ⟨k, hk, hk0, -, hkop⟩ := TopManifold.exists_boundaryCollar hS
  obtain ⟨G, hGk, hGout⟩ := TopManifold.exists_collarPush_map hk hkop
    (⟨fun z => ⟨max 0 (1 - (1 - (z.1 : ℝ)) * (1 + (z.2 : ℝ))), le_max_left _ _,
      max_le zero_le_one (by
        have h1 := z.1.2.2
        have h2 := z.2.2.1
        nlinarith)⟩, by fun_prop⟩ : C(I × I, I))
    (fun s => Subtype.ext (by simp))
  have hG0 : ∀ s, G (s, 0) = s := by
    intro s
    by_cases hs : s ∈ range k
    · obtain ⟨⟨y, τ⟩, rfl⟩ := hs
      rw [hGk]
      refine congrArg k (Prod.ext rfl (Subtype.ext ?_))
      show max 0 (1 - (1 - (τ : ℝ)) * (1 + ((0 : I) : ℝ))) = (τ : ℝ)
      simp [τ.2.1]
    · exact hGout s hs 0
  have hGB : ∀ u : I, ∀ s ∈ B, G (s, u) = s := by
    intro u s hs
    have e1 : s = k (⟨s, hs⟩, 0) := (hk0 ⟨s, hs⟩).symm
    conv_lhs => rw [e1]
    rw [hGk]
    conv_rhs => rw [e1]
    refine congrArg k (Prod.ext rfl (Subtype.ext ?_))
    show max 0 (1 - (1 - ((0 : I) : ℝ)) * (1 + (u : ℝ))) = ((0 : I) : ℝ)
    simp only [Icc.coe_zero, sub_zero, one_mul]
    exact max_eq_left (by linarith [u.2.1])
  let L : Set S := k '' {p | (p.2 : ℝ) < 1 / 2}
  have hLo : IsOpen L := TopManifold.isOpen_image_collar_lt hk hkop (by norm_num)
  have hGL : ∀ s ∈ L, G (s, 1) ∈ B := by
    rintro _ ⟨⟨y, τ⟩, hτ, rfl⟩
    have hτ' : (τ : ℝ) < 1 / 2 := hτ
    rw [hGk]
    convert y.2 using 1
    refine Eq.trans ?_ (hk0 y)
    refine congrArg k (Prod.ext rfl (Subtype.ext ?_))
    show max 0 (1 - (1 - (τ : ℝ)) * (1 + ((1 : I) : ℝ))) = ((0 : I) : ℝ)
    simp only [Icc.coe_one, Icc.coe_zero]
    exact max_eq_left (by linarith)
  let K : I → X → X := fun u => extendFun e fun s => G (s, u)
  have hK : Continuous fun z : I × X => K z.1 z.2 :=
    continuous_extendFun (T := I) he hopen
      (F := fun u s => G (s, u)) (G.continuous.comp (continuous_snd.prodMk continuous_fst))
      fun u => hGB u
  have hKe : ∀ u s, K u (e s) = e (G (s, u)) := fun u s => extendFun_apply he.injective _ s
  have hK0 : ∀ x, K 0 x = x := by
    intro x
    by_cases hr : x ∈ range e
    · obtain ⟨s, rfl⟩ := hr
      rw [hKe, hG0]
    · exact extendFun_of_notMem _ hr
  let W : Set X := (e '' Lᶜ)ᶜ
  have hWo : IsOpen W :=
    (hLo.isClosed_compl.isCompact.image he.continuous).isClosed.isOpen_compl
  have hK1 : ∀ x ∈ W, K 1 x ∈ C := by
    intro x hx
    by_cases hr : x ∈ range e
    · obtain ⟨s, rfl⟩ := hr
      rw [hKe]
      rintro ⟨s', hs', h⟩
      exact hs' (he.injective h ▸ hGL s (by_contra fun hs => hx ⟨s, hs, rfl⟩))
    · rw [show K 1 x = x from extendFun_of_notMem _ hr]
      rintro ⟨s', -, h⟩
      exact hr ⟨s', h⟩
  have hUW : e '' Bᶜ ∪ W = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ e '' Lᶜ
    · obtain ⟨s, hs, rfl⟩ := hx
      exact Or.inl ⟨s, fun hsB => hs ⟨(⟨s, hsB⟩, 0), by norm_num, hk0 _⟩, rfl⟩
    · exact Or.inr hx
  let track : ∀ x : X, Path x (K 1 x) := fun x =>
    { toFun := fun u => K u x
      continuous_toFun := hK.comp (continuous_id.prodMk continuous_const)
      source' := hK0 x
      target' := rfl }
  have htrack : ∀ x ∈ W, D _ _ (track x) = c x := by
    intro x hx
    by_cases hr : x ∈ range e
    · obtain ⟨s, rfl⟩ := hr
      have hs : G (s, 1) ∈ B := hGL s (by_contra fun hs => hx ⟨s, hs, rfl⟩)
      let τ : Path s (G (s, 1)) :=
        { toFun := fun u => G (s, u)
          continuous_toFun := G.continuous.comp (continuous_const.prodMk continuous_id)
          source' := hG0 s
          target' := rfl }
      let q := (hB.joinedIn _ hs s₀ hs₀).somePath
      rw [hc (τ.trans q), Path.map_trans, hDmul]
      rw [show D _ _ (q.map he.continuous) = 1 from hDC _ fun t => fun ⟨s', hs', h⟩ =>
        hs' (he.injective h ▸ (hB.joinedIn _ hs s₀ hs₀).somePath_mem t), mul_one]
      exact VanKampen.congr_of_forall_eq D _ _ fun u => hKe u s
    · rw [hcC x fun ⟨s', _, h⟩ => hr ⟨s', h⟩]
      refine (VanKampen.congr_of_forall_eq D (track x) (Path.refl x) fun u =>
        extendFun_of_notMem _ hr).trans ?_
      exact hDC _ fun _ => fun ⟨s', _, h⟩ => hr ⟨s', h⟩
  have hrect : VanKampen.IsCocycleOn (univ : Set X) D :=
    ⟨fun p q _ _ => hDmul p q, fun p q hp hq h => hDhom p q
      (Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
        (h.map ⟨Subtype.val, continuous_subtype_val⟩))⟩
  -- on the two open sets the function is the coboundary of the gauge
  have hsmall : ∀ {a b : X} (p : Path a b), ((∀ t, p t ∈ e '' Bᶜ) ∨ ∀ t, p t ∈ W) →
      D _ _ p * c b = c a := by
    rintro a b p (hp | hp)
    · have hpr : ∀ t, p t ∈ range e := fun t => image_subset_range _ _ (hp t)
      let φ := he.toHomeomorph
      let p' := (p.subtypeMk hpr).map φ.symm.continuous
      have hp' : ∀ t, e (p' t) = p t := fun t =>
        congrArg Subtype.val (φ.apply_symm_apply ⟨p t, hpr t⟩)
      let q := PathConnectedSpace.somePath (p' 1) s₀
      let p'' := p'.cast p'.source p'.target
      have ha : e (p' 0) = a := by rw [hp']; exact p.source
      have hb : e (p' 1) = b := by rw [hp']; exact p.target
      have h1 : c (e (p' 0)) = D _ _ (p''.map he.continuous) * c (e (p' 1)) := by
        rw [hc q, hc (p''.trans q), Path.map_trans, hDmul]
      have h2 : c a = D _ _ (p''.map he.continuous) * c b := by
        conv_lhs => rw [← ha]
        rw [h1]
        exact congrArg (D _ _ _ * ·) (congrArg c hb)
      rw [h2]
      exact congrArg (· * c b) (VanKampen.congr_of_forall_eq D _ _ fun t => (hp' t).symm)
    · have ha : a ∈ W := by simpa using hp 0
      have hb : b ∈ W := by simpa using hp 1
      let F : C(I × I, X) := ⟨fun z => K z.1 (p z.2),
        hK.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))⟩
      have h := hrect.rectangle F (s := 0) (s' := 1) (t := 0) (t' := 1) zero_le_one zero_le_one
        fun _ _ => mem_univ _
      rw [show D _ _ (VanKampen.hEdge F 0 0 1) = D _ _ p from
          VanKampen.congr_of_forall_eq D _ _ fun t => by
            show K 0 (p (Icc.convexComb 0 1 t)) = p t
            rw [hK0, Icc.convexComb_zero_one],
        show D _ _ (VanKampen.vEdge F 0 1 1) = D _ _ (track b) from
          VanKampen.congr_of_forall_eq D _ _ fun t => by
            show K (Icc.convexComb 0 1 t) (p 1) = K t b
            simp,
        show D _ _ (VanKampen.vEdge F 0 1 0) = D _ _ (track a) from
          VanKampen.congr_of_forall_eq D _ _ fun t => by
            show K (Icc.convexComb 0 1 t) (p 0) = K t a
            simp,
        show D _ _ (VanKampen.hEdge F 1 0 1) = 1 from hDC _ fun t => hK1 _ (hp _),
        mul_one, htrack b hb, htrack a ha] at h
      exact h
  -- the gauged function is trivial
  have hone : ∀ {a b : X} (p : Path a b), (c a)⁻¹ * (D _ _ p * c b) = 1 := fun {a b} p =>
    VanKampen.extension_unique (Φ := fun _ _ _ => (1 : Aᵐᵒᵖ))
      (Ψ := fun a b p => (c a)⁻¹ * (D _ _ p * c b)) hopen hWo hUW
      (fun {a b d} p q => by
        simp only [hDmul]
        group)
      (fun p q h => by simp only [hDhom p q h]) (fun _ _ => (one_mul 1).symm) (fun _ _ _ => rfl)
      (fun p h => by simp only [hsmall p h, inv_mul_cancel]) p
  induction γ using Quotient.inductionOn with | _ l =>
  have hl := hone l
  rw [mul_left_comm, inv_mul_cancel, mul_one] at hl
  have hl' : VanKampen.homFun η χ _ _ (l.map ψ.continuous) = VanKampen.homFun η χ _ _ l :=
    mul_inv_eq_one.1 hl
  rw [VanKampen.congr_of_forall_eq (VanKampen.homFun η χ) (l.map ψ.continuous)
    ((l.map ψ.continuous).cast hψ₀.symm hψ₀.symm) fun _ => rfl,
    VanKampen.homFun_loop hη, VanKampen.homFun_loop hη] at hl'
  exact (congrArg χ (FundamentalGroup.mapOfEq_apply ψ hψ₀ _)).trans (op_injective hl')

end StableMappingClass.BirmanCraggs
