import Canon.Lemmas.WebsterWilliamson.GaloisDescent.SchemeSections

/-!
# Inverse images of adic systems

A projective system of sheaves over a finite field has the property that its `m`-th member is the
quotient of the next one by the `m`-th power of a number if and only if its inverse image has it.

## Main results

* `WebsterWilliamson.QuotientStack.LisseEtale.exists_isColimit_iff`: a local description of the
  property.
* `WebsterWilliamson.QuotientStack.exists_isColimit_levelSystem_iff`
-/

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

namespace LisseEtale

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R]

/-- Sections in the kernel of an exact sequence lift locally. -/
theorem exists_app_eq_of_exact
    {C : ShortComplex (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))} (hC : C.Exact)
    {p : LisseEtale S F} {x : C.X₂.obj.obj (op p)} (hx : C.g.hom.app _ x = 0)
    (T : PrimeSpectrum p.ring) : ∃ (q : LisseEtale S F) (f : q ⟶ p), IsEtale f ∧
      T ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        ∃ y, C.f.hom.app (op q) y = C.X₂.obj.map f.op x := by
  have : (lisseEtaleTopology S F).WEqualsLocallyBijective (ModuleCat.{0} R) :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _
  have := hC.epi_kernelLift
  have : Sheaf.IsLocallySurjective (kernel.lift C.g C.f C.zero) :=
    (Sheaf.isLocallySurjective_iff_epi' _ _).2 inferInstance
  let i : kernelSheaf C.g ⟶ kernel C.g := kernel.lift _ _ (kernelSheafι_comp C.g)
  obtain ⟨q, f, ⟨y, hy⟩, hf, hT⟩ := Presheaf.imageSieve_mem (lisseEtaleTopology S F)
    (kernel.lift C.g C.f C.zero).hom (i.hom.app (op p) ⟨x, hx⟩) T
  refine ⟨q, f, hf, hT, y, ?_⟩
  have h₁ := congrArg ((kernel.ι C.g).hom.app (op q)) hy
  refine (congr(($(kernel.lift_ι C.g C.f C.zero)).hom.app (op q) y)).symm.trans (h₁.trans ?_)
  refine (NatTrans.naturality_apply (kernel.ι C.g).hom f.op _).trans (congrArg _ ?_)
  exact congr(($(kernel.lift_ι C.g _ (kernelSheafι_comp C.g))).hom.app (op p) ⟨x, hx⟩)

/-- A sheaf is the quotient of another one by a number, if locally its sections come from the other
sheaf, and those that vanish from multiples of the number. -/
theorem exists_isColimit_iff {G H : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (π : G ⟶ H)
    (N : ℕ) : (∃ h : (N • 𝟙 G) ≫ π = 0, Nonempty (IsColimit (CokernelCofork.ofπ _ h))) ↔
      ∀ (p : LisseEtale S F) (T : PrimeSpectrum p.ring),
        (∀ t : H.obj.obj (op p), ∃ (q : LisseEtale S F) (f : q ⟶ p) (s : G.obj.obj (op q)),
          IsEtale f ∧ T ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
            π.hom.app _ s = H.obj.map f.op t) ∧
        ∀ s : G.obj.obj (op p), Weil.VanishesAt H (π.hom.app _ s) T ↔
          ∃ (q : LisseEtale S F) (f : q ⟶ p) (u : G.obj.obj (op q)), IsEtale f ∧
            T ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
              G.obj.map f.op s = N • u := by
  have hN (p : LisseEtale S F) (u : G.obj.obj (op p)) : (N • 𝟙 G).hom.app (op p) u = N • u := rfl
  refine ⟨fun ⟨w, ⟨hw⟩⟩ p T ↦ ?_, fun h ↦ ?_⟩
  · have hE : (ShortComplex.mk _ _ w).Exact := ShortComplex.exact_of_g_is_cokernel _ hw
    have : Epi π := epi_of_isColimit_cofork hw
    have hE' : (ShortComplex.mk π (0 : H ⟶ G) comp_zero).Exact :=
      (ShortComplex.exact_iff_epi _ rfl).2 this
    refine ⟨fun t ↦ ?_, fun s ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨q, f, hf, hT, s, hs⟩ := exists_app_eq_of_exact hE' (x := t) rfl T
      exact ⟨q, f, s, hf, hT, hs⟩
    · rintro ⟨q, f, hf, ⟨T, rfl⟩, h⟩
      obtain ⟨q', f', hf', ⟨T, rfl⟩, u, hu⟩ := exists_app_eq_of_exact hE
        (x := G.obj.map f.op s) (congr($(π.hom.naturality f.op) s).trans h) T
      exact ⟨q', f' ≫ f, u, hf'.comp hf, ⟨T, rfl⟩,
        congr($(G.obj.map_comp f.op f'.op) s).trans hu.symm⟩
    · rintro ⟨q, f, u, hf, hT, hs⟩
      exact ⟨q, f, hf, hT, congr($(π.hom.naturality f.op) s).symm.trans
        ((congrArg (π.hom.app (op q)) hs).trans congr(($w).hom.app (op q) u))⟩
  · have w : (N • 𝟙 G) ≫ π = 0 := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
      ModuleCat.hom_ext (LinearMap.ext fun s ↦ Weil.eq_zero_of_vanishesAt fun T ↦
        ((h p.unop T).2 _).2 ⟨_, 𝟙 _, s, .id, ⟨T, rfl⟩, congr($(G.obj.map_id _) _)⟩)))
    have : Epi π := epi_of_locally fun p t ↦ ⟨Presheaf.imageSieve π.hom t, fun T ↦ by
      obtain ⟨q, f, s, hf, hT, hs⟩ := (h p T).1 t
      exact ⟨q, f, ⟨s, hs⟩, hf, hT⟩, fun _ _ h ↦ h⟩
    have hE : (ShortComplex.mk _ _ w).Exact := exact_of_locally _ fun p s hs ↦
      ⟨Presheaf.imageSieve (N • 𝟙 G).hom s, fun T ↦ by
        obtain ⟨q, f, u, hf, hT, hu⟩ := ((h p T).2 s).1
          ⟨p, 𝟙 p, .id, ⟨T, rfl⟩, (congrArg _ hs).trans (map_zero _)⟩
        exact ⟨q, f, ⟨u, hu.symm⟩, hf, hT⟩, fun _ _ h ↦ h⟩
    exact ⟨w, ⟨hE.gIsCokernel⟩⟩

end LisseEtale

open LisseEtale Chart.Model

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]
  {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)} {m : ℕ}

/-- A member of a system over `k` is the quotient by a number of the next one if and only if this
holds for the inverse image. -/
theorem exists_isColimit_levelSystem_iff (N : ℕ) :
    (∃ h : (N • 𝟙 ((levelSystem ((toWeilSheaf S F R).obj K)).obj (op (m + 1)))) ≫
      (levelSystem ((toWeilSheaf S F R).obj K)).map (homOfLE m.le_succ).op = 0,
        Nonempty (IsColimit (CokernelCofork.ofπ _ h))) ↔
      ∃ h : (N • 𝟙 (K.obj (op (m + 1)))) ≫ K.map (homOfLE m.le_succ).op = 0,
        Nonempty (IsColimit (CokernelCofork.ofπ _ h)) := by
  let π : levelImage F K (m + 1) ⟶ levelImage F K m :=
    (levelSystem ((toWeilSheaf S F R).obj K)).map (homOfLE m.le_succ).op
  let ρ : K.obj (op (m + 1)) ⟶ K.obj (op m) := K.map (homOfLE m.le_succ).op
  have hπ {p p' : LisseEtale S F} (f : p' ⟶ p) (x : (levelImage F K (m + 1)).obj.obj (op p)) :
      π.hom.app (op p') ((levelImage F K (m + 1)).obj.map f.op x) =
        (levelImage F K m).obj.map f.op (π.hom.app (op p) x) :=
    congr($(π.hom.naturality f.op) x)
  have hρ {p : LisseEtale S F} {q : LisseEtale S k} (f : p ⟶ (extendFunctor F).obj q)
      (s : (K.obj (op (m + 1))).obj.obj (op q)) : π.hom.app (op p) (pullSection K (m + 1) f s) =
        pullSection K m f (ρ.hom.app (op q) s) :=
    (pullSection_app f m.le_succ s).symm
  refine (exists_isColimit_iff π N).trans (Iff.trans ?_ (exists_isColimit_iff ρ N).symm)
  refine ⟨fun h q T ↦ ?_, fun h p T ↦ ?_⟩
  · obtain ⟨T, rfl⟩ := projection_surjective (F := F) q T
    refine ⟨fun t ↦ ?_, fun s ↦ ?_⟩
    · obtain ⟨p, a, s, ha, ⟨T, rfl⟩, hs⟩ := (h _ T).1 (pullSection K m (𝟙 _) t)
      obtain ⟨p₁, b, M₀, s₀, hb, ⟨T, rfl⟩, hs₀⟩ := exists_pullSection_eq s T
      obtain ⟨M, i, e, hi, he⟩ := exists_toExtend_comp_eq m M₀.toExtend (b ≫ a)
      refine ⟨M.scheme, e, (K.obj (op (m + 1))).obj.map i.op s₀,
        isEtale_of_comp (he ▸ hb.comp ha), ⟨_, comap_projection he T⟩,
          pullSection_toExtend_injective (F := F) M ?_⟩
      rw [← hρ, pullSection_map, hi, hs₀, hπ, hs, pullSection_map, he, map_pullSection,
        map_pullSection, Category.comp_id]
    · have h₁ : Weil.VanishesAt (K.obj (op m)) (ρ.hom.app (op q) s) (projection q T) ↔
          Weil.VanishesAt (levelImage F K m)
            (π.hom.app _ (pullSection K (m + 1) (𝟙 ((extendFunctor F).obj q)) s)) T := by
        rw [hρ]
        exact (vanishesAt_pullSection_iff .id).symm
      rw [h₁, (h _ T).2]
      constructor
      · rintro ⟨p, a, u, ha, ⟨T, rfl⟩, hu⟩
        obtain ⟨p₁, b, M₀, u₀, hb, ⟨T, rfl⟩, hu₀⟩ := exists_pullSection_eq u T
        obtain ⟨M, i, e, hi, he⟩ := exists_toExtend_comp_eq (m + 1) M₀.toExtend (b ≫ a)
        refine ⟨M.scheme, e, (K.obj (op (m + 1))).obj.map i.op u₀,
          isEtale_of_comp (he ▸ hb.comp ha), ⟨_, comap_projection he T⟩,
            pullSection_toExtend_injective (F := F) M ?_⟩
        rw [map_nsmul, pullSection_map, he, pullSection_map, hi, hu₀, ← map_nsmul, ← hu,
          map_pullSection, map_pullSection, Category.comp_id]
      · rintro ⟨r, e, u, he, ⟨y, hy⟩, hu⟩
        obtain ⟨T', hT', -⟩ := exists_projection_eq he T y hy.symm
        exact ⟨_, (extendFunctor F).map e, pullSection K (m + 1) (𝟙 _) u, he.extendFunctor,
          ⟨T', hT'⟩, by rw [map_pullSection, Category.comp_id,
            ← Category.id_comp ((extendFunctor F).map e), ← pullSection_map, hu, map_nsmul]⟩
  · refine ⟨fun t ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨p₁, a, M, s₀, ha, ⟨T, rfl⟩, hs₀⟩ := exists_pullSection_eq t T
      obtain ⟨r, g, s, hg, ⟨y, hy⟩, hs⟩ :=
        (h M.scheme (projection _ (T.comap M.toExtend.algHom.toRingHom))).1 s₀
      obtain ⟨T', hT', -⟩ := exists_projection_eq hg _ y hy.symm
      obtain ⟨p₂, b, f, T₂, hb, hbf, rfl, -⟩ := hg.extendFunctor.exists_pullback T T' hT'.symm
      exact ⟨p₂, b ≫ a, pullSection K (m + 1) f s, hb.comp ha, ⟨T₂, rfl⟩, by
        rw [hρ, hs, pullSection_map, ← hbf, ← map_pullSection, hs₀, sheaf_map_comp]⟩
    · obtain ⟨p₁, a, M, s₀, ha, ⟨T, rfl⟩, hs₀⟩ := exists_pullSection_eq x T
      have h₁ : Weil.VanishesAt (levelImage F K m) (π.hom.app (op p) x)
          (T.comap a.algHom.toRingHom) ↔ Weil.VanishesAt (K.obj (op m)) (ρ.hom.app _ s₀)
            (projection _ (T.comap M.toExtend.algHom.toRingHom)) := by
        rw [← vanishesAt_pullSection_iff M.isEtale_toExtend, ← hρ, hs₀, hπ]
        exact ⟨Weil.vanishesAt_map a, Weil.vanishesAt_of_map ha⟩
      rw [h₁, (h _ _).2]
      constructor
      · rintro ⟨r, g, u, hg, ⟨y, hy⟩, hu⟩
        obtain ⟨T', hT', -⟩ := exists_projection_eq hg _ y hy.symm
        obtain ⟨p₂, b, f, T₂, hb, hbf, rfl, -⟩ := hg.extendFunctor.exists_pullback T T' hT'.symm
        exact ⟨p₂, b ≫ a, pullSection K (m + 1) f u, hb.comp ha, ⟨T₂, rfl⟩, by
          rw [sheaf_map_comp, ← hs₀, map_pullSection, hbf, ← pullSection_map, hu, map_nsmul]⟩
      · rintro ⟨p', c, u, hc, ⟨T', hT'⟩, hu⟩
        obtain ⟨p₂, d, f, T₂, hd, hdf, rfl, -⟩ := hc.exists_pullback T T' hT'.symm
        obtain ⟨p₃, b, M₂, u₀, hb, ⟨T₃, rfl⟩, hu₀⟩ :=
          exists_pullSection_eq ((levelImage F K (m + 1)).obj.map f.op u) T₂
        obtain ⟨M', i, e, hi, he⟩ :=
          exists_toExtend_comp_eq (m + 1) M₂.toExtend ((b ≫ d) ≫ M.toExtend)
        refine ⟨M'.scheme, e, (K.obj (op (m + 1))).obj.map i.op u₀,
          isEtale_of_comp (he ▸ (hb.comp hd).comp M.isEtale_toExtend), ⟨_, comap_projection he T₃⟩,
            pullSection_toExtend_injective (F := F) M' ?_⟩
        rw [map_nsmul, pullSection_map, pullSection_map, hi, he, hu₀, ← map_pullSection, hs₀,
          ← map_nsmul, ← map_nsmul, ← hu, ← sheaf_map_comp, ← sheaf_map_comp, ← sheaf_map_comp,
          Category.assoc, hdf, Category.assoc]

end WebsterWilliamson.QuotientStack
