import Canon.Lemmas.Soergel.NullHom
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Complexes that factor through shifts of another complex

`FactorsThrough M N` says that in the homotopy category the identity of `M` is a combination of
composites `M → N(d) → M`, so that `M` is a retract of a finite sum of shifts of `N`.

If `M` factors through `A` and through `C`, if `A` has no endomorphisms of negative degree, and
if every composite `A → C(d) → A` of degree zero is null-homotopic, then `M` is contractible
(`Soergel.BimoduleComplex.FactorsThrough.contractible`).
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N P : BimoduleComplex k n}

/-- A multiple of a null-homotopic map is null-homotopic. -/
theorem IsNullHtpy.smul {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier} (c : k)
    (hf : IsNullHtpy M N a b f) : IsNullHtpy M N a b (c • f) := by
  obtain ⟨h, hh, hfh⟩ := hf
  refine ⟨c • h, hh.smul c, fun m => ?_⟩
  simp only [LinearMap.smul_apply, map_smul, hfh, smul_add, smul_comm c]

/-- The span of the null-homotopic endomorphisms of degree zero of `M` and of the composites
`M → N → M` of chain maps of opposite internal degrees. -/
def factoredMaps (M N : BimoduleComplex k n) : Submodule k (M.carrier →ₗ[k] M.carrier) :=
  Submodule.span k ({x | IsNullHtpy M M 0 0 x} ∪
    {x | ∃ (d : ℤ) (f : M.carrier →ₗ[k] N.carrier) (g : N.carrier →ₗ[k] M.carrier),
      IsChainMap M N d 0 f ∧ IsChainMap N M (-d) 0 g ∧ g ∘ₗ f = x})

/-- In the homotopy category the identity of `M` is a combination of composites through shifts
of `N`. -/
def FactorsThrough (M N : BimoduleComplex k n) : Prop :=
  LinearMap.id ∈ factoredMaps M N

/-- A null-homotopic map is among the factored maps. -/
theorem mem_factoredMaps_of_isNullHtpy {x : M.carrier →ₗ[k] M.carrier}
    (h : IsNullHtpy M M 0 0 x) : x ∈ factoredMaps M N :=
  Submodule.subset_span (Or.inl h)

/-- A composite through a shift of `N` is among the factored maps. -/
theorem comp_mem_factoredMaps {d e : ℤ} (hde : d + e = 0) {f : M.carrier →ₗ[k] N.carrier}
    {g : N.carrier →ₗ[k] M.carrier} (hf : IsChainMap M N d 0 f) (hg : IsChainMap N M e 0 g) :
    g ∘ₗ f ∈ factoredMaps M N :=
  Submodule.subset_span (Or.inr ⟨d, f, g, hf, hg.congr_deg (by omega) rfl, rfl⟩)

/-- A factored map is a chain map. -/
theorem isChainMap_of_mem_factoredMaps {x : M.carrier →ₗ[k] M.carrier}
    (hx : x ∈ factoredMaps M N) : IsChainMap M M 0 0 x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with hx | ⟨d, f, g, hf, hg, rfl⟩
    · exact IsNullHtpy.isChainMap hx
    · exact (hg.comp hf).congr_deg (by ring) (by ring)
  | zero => exact (IsNullHtpy.zero M M 0 0).isChainMap
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

namespace FactorsThrough

/-- A complex that is, up to homotopy, a retract of a shift of `N` factors through `N`. -/
theorem of_retract {d e : ℤ} (hde : d + e = 0) {f : M.carrier →ₗ[k] N.carrier}
    {g : N.carrier →ₗ[k] M.carrier} (hf : IsChainMap M N d 0 f) (hg : IsChainMap N M e 0 g)
    (h : IsNullHtpy M M 0 0 (g ∘ₗ f - LinearMap.id)) : FactorsThrough M N := by
  have := sub_mem (comp_mem_factoredMaps (M := M) hde hf hg) (mem_factoredMaps_of_isNullHtpy h)
  rwa [sub_sub_cancel] at this

/-- Homotopy equivalent complexes factor through each other. -/
theorem of_htpyEquiv (e : HtpyEquiv M N) : FactorsThrough M N := by
  obtain ⟨e⟩ := e
  exact of_retract (add_zero 0) e.isChainMap_f e.isChainMap_g e.isNullHtpy_gf

/-- Every complex factors through itself. -/
theorem refl (M : BimoduleComplex k n) : FactorsThrough M M := of_htpyEquiv (HtpyEquiv.refl M)

/-- Factoring through is transitive. -/
theorem trans (h₁ : FactorsThrough M N) (h₂ : FactorsThrough N P) : FactorsThrough M P := by
  refine (show factoredMaps M N ≤ factoredMaps M P from Submodule.span_le.2 ?_) h₁
  rintro x (hx | ⟨d, f, g, hf, hg, rfl⟩)
  · exact mem_factoredMaps_of_isNullHtpy hx
  let Φ : (N.carrier →ₗ[k] N.carrier) →ₗ[k] (M.carrier →ₗ[k] M.carrier) :=
    { toFun := fun z => g ∘ₗ z ∘ₗ f
      map_add' := fun z w => by ext m; simp
      map_smul' := fun c z => by ext m; simp }
  have hle : factoredMaps N P ≤ (factoredMaps M P).comap Φ := by
    refine Submodule.span_le.2 ?_
    rintro z (hz | ⟨d', f', g', hf', hg', rfl⟩)
    · exact mem_factoredMaps_of_isNullHtpy
        ((IsNullHtpy.comp_left hg (hz.comp_right hf)).congr_deg (by ring) (by ring))
    · exact comp_mem_factoredMaps (f := f' ∘ₗ f) (g := g ∘ₗ g') (d := d + d') (e := -d' + -d)
        (by ring) ((hf'.comp hf).congr_deg rfl (by ring)) ((hg.comp hg').congr_deg rfl (by ring))
  exact hle h₂

/-- Factoring through is compatible with tensoring on the right. -/
theorem tensorRight (h : FactorsThrough M N) (Q : BimoduleComplex k n) :
    FactorsThrough (M.tensor Q) (N.tensor Q) := by
  suffices H : ∀ x ∈ factoredMaps M N, ∃ hx : ∀ i m, x (M.xr i m) = M.xr i (x m),
      tensorMap x (LinearMap.id : Q.carrier →ₗ[k] Q.carrier) hx (fun _ _ => rfl) ∈
        factoredMaps (M.tensor Q) (N.tensor Q) by
    obtain ⟨hx, hmem⟩ := H _ h
    rwa [tensorMap_id] at hmem
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with hx | ⟨d, f, g, hf, hg, rfl⟩
    · exact ⟨hx.isChainMap.xr, mem_factoredMaps_of_isNullHtpy (hx.tensorRight Q)⟩
    · refine ⟨(hg.comp hf).xr, ?_⟩
      have e : tensorMap (g ∘ₗ f) (LinearMap.id : Q.carrier →ₗ[k] Q.carrier) (hg.comp hf).xr
          (fun _ _ => rfl) = tensorMap g LinearMap.id hg.xr (fun _ _ => rfl) ∘ₗ
            tensorMap f LinearMap.id hf.xr (fun _ _ => rfl) :=
        tensor_ext M Q fun m q => by
          simp only [tensorMap_tmul, LinearMap.comp_apply, LinearMap.id_coe, id_eq]
      rw [e]
      exact comp_mem_factoredMaps (add_neg_cancel d) (hf.tensorRight Q) (hg.tensorRight Q)
  | zero =>
    refine ⟨fun i m => (map_zero (M.xr i)).symm, ?_⟩
    convert zero_mem (factoredMaps (M.tensor Q) (N.tensor Q))
    exact tensor_ext M Q fun m q => by
      simp only [tensorMap_tmul, LinearMap.zero_apply, zero_tmul]
  | add x y _ _ hx hy =>
    obtain ⟨hx', hxm⟩ := hx
    obtain ⟨hy', hym⟩ := hy
    refine ⟨fun i m => by simp only [LinearMap.add_apply, hx', hy', map_add], ?_⟩
    convert add_mem hxm hym
    exact tensor_ext M Q fun m q => by
      simp only [tensorMap_tmul, LinearMap.add_apply, add_tmul]
  | smul c x _ hx =>
    obtain ⟨hx', hxm⟩ := hx
    refine ⟨fun i m => by simp only [LinearMap.smul_apply, hx', map_smul], ?_⟩
    convert Submodule.smul_mem _ c hxm
    exact tensor_ext M Q fun m q => by
      simp only [tensorMap_tmul, LinearMap.smul_apply, smul_tmul]

/-- Factoring through is compatible with tensoring on the left. -/
theorem tensorLeft (Q : BimoduleComplex k n) (h : FactorsThrough M N) :
    FactorsThrough (Q.tensor M) (Q.tensor N) := by
  suffices H : ∀ x ∈ factoredMaps M N, ∃ hx : ∀ i m, x (M.xl i m) = M.xl i (x m),
      tensorMap (LinearMap.id : Q.carrier →ₗ[k] Q.carrier) x (fun _ _ => rfl) hx ∈
        factoredMaps (Q.tensor M) (Q.tensor N) by
    obtain ⟨hx, hmem⟩ := H _ h
    rwa [tensorMap_id] at hmem
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with hx | ⟨d, f, g, hf, hg, rfl⟩
    · exact ⟨hx.isChainMap.xl, mem_factoredMaps_of_isNullHtpy (hx.tensorLeft Q)⟩
    · refine ⟨(hg.comp hf).xl, ?_⟩
      have e : tensorMap (LinearMap.id : Q.carrier →ₗ[k] Q.carrier) (g ∘ₗ f) (fun _ _ => rfl)
          (hg.comp hf).xl = tensorMap LinearMap.id g (fun _ _ => rfl) hg.xl ∘ₗ
            tensorMap LinearMap.id f (fun _ _ => rfl) hf.xl :=
        tensor_ext Q M fun q m => by
          simp only [tensorMap_tmul, LinearMap.comp_apply, LinearMap.id_coe, id_eq]
      rw [e]
      exact comp_mem_factoredMaps (add_neg_cancel d) (hf.tensorLeft Q) (hg.tensorLeft Q)
  | zero =>
    refine ⟨fun i m => (map_zero (M.xl i)).symm, ?_⟩
    convert zero_mem (factoredMaps (Q.tensor M) (Q.tensor N))
    exact tensor_ext Q M fun q m => by
      simp only [tensorMap_tmul, LinearMap.zero_apply, tmul_zero]
  | add x y _ _ hx hy =>
    obtain ⟨hx', hxm⟩ := hx
    obtain ⟨hy', hym⟩ := hy
    refine ⟨fun i m => by simp only [LinearMap.add_apply, hx', hy', map_add], ?_⟩
    convert add_mem hxm hym
    exact tensor_ext Q M fun q m => by
      simp only [tensorMap_tmul, LinearMap.add_apply, tmul_add]
  | smul c x _ hx =>
    obtain ⟨hx', hxm⟩ := hx
    refine ⟨fun i m => by simp only [LinearMap.smul_apply, hx', map_smul], ?_⟩
    convert Submodule.smul_mem _ c hxm
    exact tensor_ext Q M fun q m => by
      simp only [tensorMap_tmul, LinearMap.smul_apply, tmul_smul]

variable {A C : BimoduleComplex k n}

/-- The endomorphisms of degree zero of `A` that pass through `M` are null-homotopic, when `M`
factors through `C` and every composite `A → C → A` of degree zero is. -/
theorem isNullHtpy_comp (hC : FactorsThrough M C)
    (hcomp : ∀ (d : ℤ) (u : A.carrier →ₗ[k] C.carrier) (v : C.carrier →ₗ[k] A.carrier),
      IsChainMap A C d 0 u → IsChainMap C A (-d) 0 v → IsNullHtpy A A 0 0 (v ∘ₗ u))
    {d : ℤ} {γ : M.carrier →ₗ[k] A.carrier} {g : A.carrier →ₗ[k] M.carrier}
    (hγ : IsChainMap M A d 0 γ) (hg : IsChainMap A M (-d) 0 g) :
    IsNullHtpy A A 0 0 (γ ∘ₗ g) := by
  suffices H : ∀ x ∈ factoredMaps M C, IsNullHtpy A A 0 0 (γ ∘ₗ x ∘ₗ g) by
    simpa using H _ hC
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with hx | ⟨d', f', g', hf', hg', rfl⟩
    · exact (IsNullHtpy.comp_left hγ (hx.comp_right hg)).congr_deg (by ring) (by ring)
    · exact hcomp (d' - d) (f' ∘ₗ g) (γ ∘ₗ g') ((hf'.comp hg).congr_deg (by ring) (by ring))
        ((hγ.comp hg').congr_deg (by ring) (by ring))
  | zero => simpa using IsNullHtpy.zero A A 0 0
  | add x y _ _ hx hy => simpa [LinearMap.add_comp, LinearMap.comp_add] using hx.add hy
  | smul c x _ hx => simpa [LinearMap.smul_comp, LinearMap.comp_smul] using hx.smul c

open Classical in
/-- A complex that factors through `A` and through `C` is contractible, if `A` has no
endomorphisms of negative degree and every composite `A → C → A` of degree zero is
null-homotopic. -/
theorem contractible (hA : FactorsThrough M A) (hC : FactorsThrough M C)
    (hneg : ∀ d < 0, NullHom A A d 0)
    (hcomp : ∀ (d : ℤ) (u : A.carrier →ₗ[k] C.carrier) (v : C.carrier →ₗ[k] A.carrier),
      IsChainMap A C d 0 u → IsChainMap C A (-d) 0 v → IsNullHtpy A A 0 0 (v ∘ₗ u)) :
    Contractible M := by
  obtain ⟨T, hT, hid⟩ := Submodule.mem_span_finite_of_mem_span hA
  have hdeg : ∀ x : M.carrier →ₗ[k] M.carrier, x ∈ T → ∃ D : ℤ, IsNullHtpy M M 0 0 x ∨
      ∃ (f : M.carrier →ₗ[k] A.carrier) (g : A.carrier →ₗ[k] M.carrier),
        IsChainMap M A D 0 f ∧ IsChainMap A M (-D) 0 g ∧ g ∘ₗ f = x := fun x hx => by
    rcases hT hx with h | ⟨d, f, g, hf, hg, rfl⟩
    · exact ⟨0, Or.inl h⟩
    · exact ⟨d, Or.inr ⟨f, g, hf, hg, rfl⟩⟩
  choose D hD using hdeg
  let E : Finset ℤ := T.attach.image fun x => D x.1 x.2
  have key : ∀ (m : ℕ) (d : ℤ) (γ : M.carrier →ₗ[k] A.carrier),
      (E.filter (· < d)).card = m → IsChainMap M A d 0 γ → IsNullHtpy M A d 0 γ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro d γ hm hγ
      suffices H : ∀ x ∈ Submodule.span k (T : Set (M.carrier →ₗ[k] M.carrier)),
          IsNullHtpy M A d 0 (γ ∘ₗ x) by
        simpa using H _ hid
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        rcases hD x hx with h | ⟨f, g, hf, hg, rfl⟩
        · exact (IsNullHtpy.comp_left hγ h).congr_deg (zero_add d) (add_zero 0)
        obtain ⟨e, he⟩ : ∃ e, e = D (g ∘ₗ f) hx := ⟨_, rfl⟩
        rw [← he] at hf hg
        rcases lt_trichotomy e d with hlt | heq | hgt
        · have hmem : e ∈ E.filter (· < d) := Finset.mem_filter.2
            ⟨Finset.mem_image.2 ⟨⟨_, hx⟩, Finset.mem_attach _ _, he.symm⟩, hlt⟩
          have hcard : (E.filter (· < e)).card < m := by
            refine hm ▸ Finset.card_lt_card
              ⟨fun z hz => ?_, fun h => ?_⟩
            · rw [Finset.mem_filter] at hz ⊢
              exact ⟨hz.1, hz.2.trans hlt⟩
            · exact lt_irrefl e (Finset.mem_filter.1 (h hmem)).2
          exact (IsNullHtpy.comp_left (hγ.comp hg) (ih _ hcard e f rfl hf)).congr_deg
            (by ring) (by ring)
        · subst heq
          exact ((isNullHtpy_comp hC hcomp hγ hg).comp_right hf).congr_deg (by ring) (by ring)
        · have h0 := hneg (-e + d) (by omega) (γ ∘ₗ g) ((hγ.comp hg).congr_deg rfl (by ring))
          exact (h0.comp_right hf).congr_deg (by ring) (by ring)
      | zero => simpa using IsNullHtpy.zero M A d 0
      | add x y _ _ hx hy => simpa [LinearMap.comp_add] using hx.add hy
      | smul c x _ hx => simpa [LinearMap.comp_smul] using hx.smul c
  suffices H : ∀ x ∈ Submodule.span k (T : Set (M.carrier →ₗ[k] M.carrier)),
      IsNullHtpy M M 0 0 x from H _ hid
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hD x hx with h | ⟨f, g, hf, hg, rfl⟩
    · exact h
    · exact (IsNullHtpy.comp_left hg (key _ _ f rfl hf)).congr_deg (by ring) (by ring)
  | zero => exact IsNullHtpy.zero M M 0 0
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

end FactorsThrough

end BimoduleComplex

end Soergel
